import LeanQueueingTheory.Probability.DeviationScale
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.HasLaw

/-! # Sample means and separating exponential estimates in one dimension -/
namespace LeanQueueingTheory.Probability.LargeDeviations.Cramer
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section

abbrev sample (μ : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)
def average (n : ℕ) (u : Fin n → ℝ) := (∑ i, u i)/(n:ℝ)
@[fun_prop] theorem measurable_average (n : ℕ) : Measurable (average n) := by
  unfold average; fun_prop

def prob (μ : Measure ℝ) (n : ℕ) (B : Set ℝ) := sample μ n (average n ⁻¹' B)

theorem prob_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {n : ℕ} {X : Fin n → Ω → ℝ} (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | average n (fun i => X i ω) ∈ B} = prob μ n B := by
  have joint := ind.hasLaw_pi law
  rw [prob,sample,←joint.map_eq,Measure.map_apply_of_aemeasurable joint.aemeasurable ((measurable_average n) hB)]
  rfl

def box (n : ℕ) : Set ℝ := Icc (-(n:ℝ)) n
theorem box_mono : Monotone box := fun _ _ h =>
  Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
theorem boxes_cover : (⋃ n, box n) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n,hn⟩ := exists_nat_ge |x|
  exact mem_iUnion.mpr ⟨n,neg_le.mp ((neg_le_abs x).trans hn), (le_abs_self x).trans hn⟩

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
abbrev Tilt (μ : Measure ℝ) := {θ : ℝ // Integrable (fun u : ℝ => exp (θ*u)) μ}
def halfspace (μ : Measure ℝ) (θ b : ℝ) : Set ℝ := {x | b < θ*x-cgf id μ θ}

/-- Exponential Markov inequality on a half-line chosen by a signed tilt. -/
theorem halfspace_bound (θ : Tilt μ) {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (sample μ n).real (average n ⁻¹' halfspace μ θ b) ≤ exp (-(n:ℝ)*b) := by
  let f := fun u : Fin n → ℝ => ∏ i, exp (θ.val*u i)
  let c := cgf id μ θ
  have hi : Integrable f (sample μ n) := Integrable.fintype_prod (fun _ => θ.property)
  have he : (∫ u, f u ∂sample μ n) = exp ((n:ℝ)*c) := by
    rw [Real.exp_nat_mul,exp_cgf (X := id) θ.property]
    simpa [f,mgf] using integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (fun u : ℝ => exp (θ.val*u))
  have sub : average n ⁻¹' halfspace μ θ b ⊆ {u | exp ((n:ℝ)*(b+c)) ≤ f u} := by
    intro u hu
    change b < θ.val*((∑ i,u i)/(n:ℝ))-c at hu
    simp only [f,← Real.exp_sum,← Finset.mul_sum,mem_ofPred_eq,Real.exp_le_exp]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have h := (lt_div_iff₀ hn').mp (show b+c < (θ.val*(∑ i,u i))/(n:ℝ) by
      rw [mul_div_assoc]; linarith)
    linarith
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := sample μ n) (f := f) (ae_of_all _ (fun u => Finset.prod_nonneg (fun i _ => (exp_pos _).le))) hi (exp ((n:ℝ)*(b+c)))
  rw [he] at hm
  apply (measureReal_mono sub).trans
  apply (le_div_iff₀' (exp_pos _)).mpr hm |>.trans_eq
  rw [←Real.exp_sub]; congr 1; ring

/-- A truncated mean is strictly below any positive separating cost. The
original law may have infinite first moment or a one-sided MGF domain. -/
theorem exists_center {b : ℝ} (hb : 0 < b) :
    ∃ m : ℝ, ∀ θ : Tilt μ, θ.val*m-cgf id μ θ < b := by
  have hmass : ENNReal.ofReal (exp (-b)) < ⨆ n, μ (box n) := by
    rw [←box_mono.measure_iUnion,boxes_cover,measure_univ,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le |>.mpr (exp_lt_one_iff.mpr (by linarith))
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hmass
  let H := box n
  let w := μ.real H
  have hw : exp (-b) < w := by
    change _ < (μ (box n)).toReal
    rwa [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hw' := (exp_pos _).trans hw
  let m := (∫ u in H, u ∂μ)/w
  refine ⟨m,fun θ => ?_⟩
  have hi : IntegrableOn (fun u : ℝ => u) H μ := continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have im : IntegrableOn (fun u : ℝ => θ.val*(u-m)+1) H μ :=
    ((hi.sub (integrable_const m)).const_mul _).add (integrable_const _)
  have ie : Integrable (fun u : ℝ => exp (θ.val*(u-m))) μ := by
    simpa only [mul_sub,exp_sub,div_eq_mul_inv] using θ.property.mul_const ((exp (θ.val*m))⁻¹)
  have hlow := integral_mono im ie.integrableOn (fun u => add_one_le_exp (θ.val*(u-m)))
  have hd : IntegrableOn (fun u : ℝ => u-m) H μ := hi.sub (integrable_const m)
  have hd' : IntegrableOn (fun u : ℝ => θ.val*(u-m)) H μ := hd.const_mul _
  rw [integral_add hd' (integrable_const (1:ℝ)),integral_const_mul,
    integral_sub hi (integrable_const m)] at hlow
  simp only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,mul_one] at hlow
  have avg : (∫ u in H, u ∂μ) = w*m := by dsimp [m]; field_simp
  change θ.val*((∫ u in H, u ∂μ)-w*m)+w ≤ _ at hlow
  rw [avg,sub_self,mul_zero,zero_add] at hlow
  have h := hw.trans_le (hlow.trans (setIntegral_le_integral ie (ae_of_all _ (fun _ => (exp_pos _).le))))
  simp only [mul_sub,exp_sub,integral_div] at h
  have gt := (lt_div_iff₀ (exp_pos _)).mp h
  change exp (-b)*exp (θ.val*m) < mgf id μ θ at gt
  rw [←Real.exp_add,←exp_cgf (X := id) θ.property,Real.exp_lt_exp] at gt
  linarith

end
end LeanQueueingTheory.Probability.LargeDeviations.Cramer
