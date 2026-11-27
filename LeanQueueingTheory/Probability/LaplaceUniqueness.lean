import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.HasLaw

/-! # Uniqueness of a nonnegative duration law from its Laplace transform

Map a duration to exp(-x) in the unit interval. Integer Laplace arguments
give all moments of this compactly supported variable. Polynomial
approximation then identifies the whole law, including any atom at zero.
-/
namespace LeanQueueingTheory.Probability.LaplaceUniqueness
open MeasureTheory ProbabilityTheory Set Polynomial Real
open scoped Polynomial

theorem unitInterval_moments (μ ν : Measure unitInterval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, ∫ x, (x:ℝ)^n ∂μ = ∫ x, (x:ℝ)^n ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hpoly (p : ℝ[X]) : ∫ x : unitInterval, p.eval (x:ℝ) ∂μ = ∫ x : unitInterval, p.eval (x:ℝ) ∂ν := by
    have calcInt (P : Measure unitInterval) [IsProbabilityMeasure P] :
        ∫ x : unitInterval, p.eval (x:ℝ) ∂P =
          ∑ k ∈ Finset.range (p.natDegree+1), p.coeff k * ∫ x : unitInterval, (x:ℝ)^k ∂P := by
      simp_rw [eval_eq_sum_range]
      rw [integral_finsetSum]
      · simp only [integral_const_mul]
      · intro k _
        exact Integrable.const_mul (Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
          (ae_of_all _ (fun x : unitInterval => by
            rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg x.2.1 _)]
            exact pow_le_one₀ x.2.1 x.2.2))) _
    simp only [calcInt,h]
  by_contra hn
  let δ := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|
  have hd : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap (δ/3) (by positivity)
  let g := p.toContinuousMapOn unitInterval
  have bound (P : Measure unitInterval) [IsProbabilityMeasure P] :
      |(∫ x, g x ∂P) - ∫ x, f x ∂P| ≤ δ/3 := by
    have ig : Integrable (fun x => g x) P := (BoundedContinuousFunction.mkOfCompact g).integrable P
    rw [← integral_sub ig (f.integrable P),
      ← Real.norm_eq_abs]
    have hh (x : unitInterval) : ‖g x - f x‖ ≤ δ/3 := ((g-f.toContinuousMap).norm_coe_le_norm x).trans hp.le
    simpa using norm_integral_le_of_norm_le_const (ae_of_all P hh)
  have same : (∫ x, g x ∂μ) = ∫ x, g x ∂ν := hpoly p
  have hm := abs_le.mp (bound μ)
  have hv := abs_le.mp (bound ν)
  rw [same] at hm
  have upper : δ ≤ δ/3+δ/3 := by apply abs_le.mpr; constructor <;> linarith
  linarith

private noncomputable def encode (x : ℝ) : unitInterval :=
  ⟨exp (-max x 0),(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private theorem measurable_encode : Measurable encode := by
  unfold encode
  fun_prop

private noncomputable def decode (x : unitInterval) : ℝ := -log (x:ℝ)

theorem ext {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ᵐ x ∂μ, 0 ≤ x) (hn : ∀ᵐ x ∂ν, 0 ≤ x)
    (laplace : ∀ n : ℕ, ∫ x, exp (-((n:ℝ)*x)) ∂μ = ∫ x, exp (-((n:ℝ)*x)) ∂ν) : μ = ν := by
  let P := μ.map encode
  let Q := ν.map encode
  let : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map measurable_encode.aemeasurable
  let : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map measurable_encode.aemeasurable
  have moments (R : Measure ℝ) (hr : ∀ᵐ x ∂R, 0 ≤ x) (k : ℕ) :
      (∫ x : unitInterval, (x:ℝ)^k ∂R.map encode) = ∫ x, exp (-((k:ℝ)*x)) ∂R := by
    rw [integral_map measurable_encode.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [hr] with x hx
    change (exp (-max x 0))^k = _
    rw [max_eq_left hx,← exp_nat_mul,mul_neg]
  have h : P = Q := unitInterval_moments P Q (fun k => (moments μ hm k).trans ((laplace k).trans (moments ν hn k).symm))
  have recover (R : Measure ℝ) (hr : ∀ᵐ x ∂R, 0 ≤ x) : (R.map encode).map decode = R := by
    rw [Measure.map_map (show Measurable decode from measurable_subtype_coe.log.neg) measurable_encode]
    have he : decode ∘ encode =ᵐ[R] id := hr.mono (fun x hx => by simp [decode,encode,max_eq_left hx])
    rw [Measure.map_congr he,Measure.map_id]
  exact (recover μ hm).symm.trans ((congrArg (fun S : Measure unitInterval => S.map decode) h).trans (recover ν hn))

end LeanQueueingTheory.Probability.LaplaceUniqueness
