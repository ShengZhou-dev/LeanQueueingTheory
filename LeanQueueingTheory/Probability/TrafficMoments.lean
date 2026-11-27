import LeanQueueingTheory.Probability.CountMoments
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Standardized moments of independent sums and covariance of adjacent count windows -/
namespace LeanQueueingTheory.Probability.CountMoments
open MeasureTheory ProbabilityTheory Real
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Compute an integrable statistic of a count from its singleton probabilities. -/
theorem count_expectation (N : Ω → ℕ) (hm : AEMeasurable N P) (f : ℕ → ℝ)
    (hi : Integrable (f ∘ N) P) :
    (∫ ω, f (N ω) ∂P) = ∑' k, P.real {ω | N ω = k} * f k := by
  have hf : Measurable f := measurable_of_countable f
  have law : HasLaw N (P.map N) P := ⟨hm, rfl⟩
  have h := law.integral_comp (f := f) hf.aestronglyMeasurable
  rw [integral_countable ((integrable_map_measure hf.aestronglyMeasurable hm).mpr hi)] at h
  simpa only [map_measureReal_apply_of_aemeasurable hm (measurableSet_singleton _),
    smul_eq_mul, Function.comp_apply, Set.preimage, Set.mem_singleton_iff] using h

/-- Equations (2.2.2)–(2.2.4) for a finite-third-moment traffic count. -/
theorem count_moments (N : Ω → ℕ) (hm : AEMeasurable N P) (h3 : MemLp (fun ω => (N ω : ℝ)) 3 P) :
    let X := fun ω => (N ω : ℝ)
    let m := ∫ ω, X ω ∂P
    m = (∑' k, P.real {ω | N ω = k} * (k : ℝ)) ∧
    variance X P = (∑' k, P.real {ω | N ω = k} * ((k : ℝ) - m) ^ 2) ∧
    centralMoment X 3 P = ∑' k, P.real {ω | N ω = k} * ((k : ℝ) - m) ^ 3 := by
  let X := fun ω => (N ω : ℝ)
  let m := ∫ ω, X ω ∂P
  have hc : MemLp (fun ω => X ω - m) 3 P := h3.sub (memLp_const _)
  have h2 := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mp (hc.mono_exponent (by norm_num))
  have cube : Integrable ((fun ω => X ω - m) ^ 3) P := by
    apply (integrable_norm_iff (hc.aestronglyMeasurable.pow 3)).mp
    simpa only [Pi.pow_apply, norm_pow] using hc.integrable_norm_pow' (p := 3)
  refine ⟨count_expectation N hm Nat.cast (h3.integrable (by norm_num)), ?_, ?_⟩
  · rw [variance_eq_integral h3.aemeasurable]
    exact count_expectation N hm (fun k => ((k : ℝ) - m) ^ 2) h2
  · have h := count_expectation N hm (fun k => ((k : ℝ) - m) ^ 3) (by
      simpa only [Function.comp_def, Pi.pow_def, X] using cube)
    simpa only [centralMoment, Pi.pow_def, Pi.sub_def, m, X] using h

/-- Equation (2.2.13) for two consecutive count increments with the same
variance. Independence of the two windows is unnecessary. -/
theorem adjacent_covariance {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (same : variance Y P = variance X P) :
    covariance X Y P = variance (X + Y) P / 2 - variance X P := by
  rw [variance_add hx hy, same]
  ring

/-- The SCV and skewness of an iid sum scale as 1/n and 1/sqrt(n).
The mean and variance assumptions ensure that the standardized ratios
have their usual probabilistic meaning. -/
theorem iid_shape {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (Z : Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 3 P) (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) Z P P)
    (mean_pos : 0 < ∫ ω, Z ω ∂P) (var_pos : 0 < variance Z P) :
    let T := ∑ i, X i
    variance T P / (∫ ω, T ω ∂P) ^ 2 = (variance Z P / (∫ ω, Z ω ∂P) ^ 2) / n ∧
    centralMoment T 3 P / (sqrt (variance T P)) ^ 3 =
      (centralMoment Z 3 P / (sqrt (variance Z P)) ^ 3) / sqrt n := by
  dsimp only
  have hv : variance (∑ i, X i) P = n * variance Z P := by
    rw [IndepFun.variance_sum (fun i _ => (hX i).mono_exponent (by norm_num))
      (fun _ _ _ _ hij => ind.indepFun hij)]
    simp [(same _).variance_eq]
  have hm : (∫ ω, (∑ i, X i) ω ∂P) = n * (∫ ω, Z ω ∂P) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp [(same _).integral_eq]
  have h3 (i) : centralMoment (X i) 3 P = centralMoment Z 3 P := by
    have h := ((same i).comp (show Measurable (fun x : ℝ => (x - ∫ ω, Z ω ∂P) ^ 3) by fun_prop)).integral_eq
    simpa [centralMoment, Function.comp_def, (same i).integral_eq, Pi.pow_apply, Pi.sub_apply] using h
  rw [hv, hm, centralMoment_three_sum X _ hX ind]
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [sqrt_mul np.le]
  constructor
  · field_simp [np.ne', mean_pos.ne']
  · have en := sq_sqrt np.le
    have pos := sqrt_pos.mpr np
    have vpos := sqrt_pos.mpr var_pos
    field_simp [pos.ne', vpos.ne']; grind

omit [IsProbabilityMeasure P] in
/-- Exponential transforms factor on the common domain of integrability.
Negative tilt gives the Laplace transform. -/
theorem finite_sum_mgf {ι : Type*} (X : ι → Ω → ℝ) (s : Finset ι) (ind : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (t : ℝ)
    (hi : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) P) :
    mgf (∑ i ∈ s, X i) P t = ∏ i ∈ s, mgf (X i) P t ∧
    cgf (∑ i ∈ s, X i) P t = ∑ i ∈ s, cgf (X i) P t :=
  ⟨ind.mgf_sum hm s, ind.cgf_sum hm hi⟩

end LeanQueueingTheory.Probability.CountMoments
