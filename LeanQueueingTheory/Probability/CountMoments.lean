import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance

/-! # Moments of independent source counts (sections 2.2.1 and 2.2.5) -/
namespace LeanQueueingTheory.Probability.CountMoments
open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_cube {X : Ω → ℝ} (hX : MemLp X 3 P) :
    Integrable (X ^ 3) P := by
  apply (integrable_norm_iff (hX.aestronglyMeasurable.pow 3)).mp
  simpa [Pi.pow_apply, norm_pow] using (hX.integrable_norm_pow' (p := 3))

/-- The mixed terms in the centered cube vanish by independence. -/
theorem centralMoment_three_add {X Y : Ω → ℝ} (hx : MemLp X 3 P) (hy : MemLp Y 3 P)
    (hind : IndepFun X Y P) :
    centralMoment (X + Y) 3 P = centralMoment X 3 P + centralMoment Y 3 P := by
  let A := X - fun _ => ∫ ω, X ω ∂P
  let B := Y - fun _ => ∫ ω, Y ω ∂P
  have ha : MemLp A 3 P := hx.sub (memLp_const _)
  have hb : MemLp B 3 P := hy.sub (memLp_const _)
  have hi : IndepFun A B P := hind.comp (measurable_id.sub measurable_const)
    (measurable_id.sub measurable_const)
  have hab : IndepFun (A ^ 2) B P := by
    simpa [Function.comp_def, ← Pi.pow_def] using hi.comp (measurable_id.pow_const (2 : ℕ)) measurable_id
  have hba : IndepFun A (B ^ 2) P := by
    simpa [Function.comp_def, ← Pi.pow_def] using hi.comp measurable_id (measurable_id.pow_const (2 : ℕ))
  have ha2 : Integrable (A ^ 2) P := memLp_two_iff_integrable_sq ha.aestronglyMeasurable
    |>.mp (ha.mono_exponent (by norm_num))
  have hb2 : Integrable (B ^ 2) P := memLp_two_iff_integrable_sq hb.aestronglyMeasurable
    |>.mp (hb.mono_exponent (by norm_num))
  have hmix := hab.integrable_mul ha2 (hb.integrable (by norm_num))
  have hmix' := hba.integrable_mul (ha.integrable (by norm_num)) hb2
  have hA : ∫ ω, A ω ∂P = 0 := by
    simp [A, integral_sub (hx.integrable (by norm_num)) (integrable_const _)]
  have hB : ∫ ω, B ω ∂P = 0 := by
    simp [B, integral_sub (hy.integrable (by norm_num)) (integrable_const _)]
  have hcenter : (X + Y - fun _ => ∫ ω, (X + Y) ω ∂P) = A + B := by
    ext ω
    simp only [Pi.add_apply, A, B, Pi.sub_apply,
      integral_add (hx.integrable (by norm_num)) (hy.integrable (by norm_num))]
    ring
  rw [centralMoment, hcenter, show (A+B)^3 =
    (A^3 + B^3) + (A^2 * B + A * B^2) + (A^2 * B + A * B^2) + (A^2 * B + A * B^2) by ring]
  have h1 := (integrable_cube ha).add (integrable_cube hb)
  have h2 := hmix.add hmix'
  rw [integral_add' ((h1.add h2).add h2) h2,
    integral_add' (h1.add h2) h2, integral_add' h1 h2,
    integral_add' (integrable_cube ha) (integrable_cube hb), integral_add' hmix hmix',
    hab.integral_mul_eq_mul_integral ha2.aestronglyMeasurable hb.aestronglyMeasurable,
    hba.integral_mul_eq_mul_integral ha.aestronglyMeasurable hb2.aestronglyMeasurable,
    hA, hB, mul_zero, zero_mul]
  simp only [add_zero]
  rfl

theorem centralMoment_three_sum (X : ι → Ω → ℝ) (s : Finset ι)
    (hX : ∀ i, MemLp (X i) 3 P) (hind : iIndepFun X P) :
    centralMoment (∑ i ∈ s, X i) 3 P = ∑ i ∈ s, centralMoment (X i) 3 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [centralMoment_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, centralMoment_three_add, ih]
    · exact hX i
    · exact memLp_finsetSum' _ (fun j _ => hX j)
    · exact (hind.indepFun_finsetSum_of_notMem₀ (fun j => (hX j).aemeasurable) hi).symm

/-- Course theorem 2.5 at an arbitrary observation horizon. The source means
may differ. The skewness index here divides the third central moment by the mean. -/
theorem superposition_indices (X : ι → Ω → ℝ) (s : Finset ι) (hs : s.Nonempty)
    (hX : ∀ i, MemLp (X i) 3 P) (hind : iIndepFun X P)
    (hm : ∀ i ∈ s, 0 < ∫ ω, X i ω ∂P) {I S : ℝ}
    (hI : ∀ i ∈ s, variance (X i) P / (∫ ω, X i ω ∂P) = I)
    (hS : ∀ i ∈ s, centralMoment (X i) 3 P / (∫ ω, X i ω ∂P) = S) :
    variance (∑ i ∈ s, X i) P / (∫ ω, (∑ i ∈ s, X i) ω ∂P) = I ∧
    centralMoment (∑ i ∈ s, X i) 3 P / (∫ ω, (∑ i ∈ s, X i) ω ∂P) = S := by
  have hmean : (∫ ω, (∑ i ∈ s, X i) ω ∂P) = ∑ i ∈ s, ∫ ω, X i ω ∂P := by
    simp only [Finset.sum_apply]
    exact integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))
  rw [hmean, centralMoment_three_sum X s hX hind,
    IndepFun.variance_sum (fun i _ => (hX i).mono_exponent (by norm_num))
      (fun _ _ _ _ hij => hind.indepFun hij)]
  have hpos := Finset.sum_pos hm hs
  constructor
  · apply (div_eq_iff hpos.ne').mpr
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => (div_eq_iff (hm i hi).ne').mp (hI i hi))
  · apply (div_eq_iff hpos.ne').mpr
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => (div_eq_iff (hm i hi).ne').mp (hS i hi))

end LeanQueueingTheory.Probability.CountMoments
