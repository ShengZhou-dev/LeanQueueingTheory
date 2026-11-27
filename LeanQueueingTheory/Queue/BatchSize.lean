import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count

/-! # Batch size seen by an individual arrival (course theorem 6.3)
The second coordinate labels a customer of a batch, from zero through size−1.
Drawing an individual gives each such label unit weight.
-/
namespace LeanQueueingTheory.Queue.BatchSize
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
def eligible : Set (ℕ × ℕ) := {x | x.2 < x.1}
private theorem eligible_measurable : MeasurableSet eligible := measurableSet_lt measurable_snd measurable_fst

noncomputable def individuals (μ : Measure ℕ) := cond (μ.prod Measure.count) eligible
noncomputable def observed (μ : Measure ℕ) := (individuals μ).map Prod.fst

private theorem fiber (n : ℕ) : Prod.mk n ⁻¹' eligible = (Finset.range n : Set ℕ) := by
  ext i
  simp [eligible]

theorem total (μ : Measure ℕ) : μ.prod Measure.count eligible = ∫⁻ n, (n : ℝ≥0∞) ∂μ := by
  rw [Measure.prod_apply eligible_measurable]
  simp only [fiber, Measure.count_apply_finset, Finset.card_range]

theorem total_eq_mean (μ : Measure ℕ) (hi : Integrable (fun n : ℕ => (n : ℝ)) μ) :
    μ.prod Measure.count eligible = ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂μ) := by
  rw [total, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun n => Nat.cast_nonneg n))]
  simp

theorem probability (μ : Measure ℕ) (hi : Integrable (fun n : ℕ => (n : ℝ)) μ)
    (hp : 0 < ∫ n : ℕ, (n : ℝ) ∂μ) : IsProbabilityMeasure (observed μ) := by
  let : IsProbabilityMeasure (individuals μ) := cond_isProbabilityMeasure_of_finite
    ((total_eq_mean μ hi).symm ▸ (ENNReal.ofReal_pos.mpr hp).ne')
    ((total_eq_mean μ hi).symm ▸ ENNReal.ofReal_ne_top)
  exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

theorem customer_mass (μ : Measure ℕ) (hi : Integrable (fun n : ℕ => (n : ℝ)) μ)
    (hp : 0 < ∫ n : ℕ, (n : ℝ) ∂μ) (j : ℕ) :
    (observed μ).real {j} = j * μ.real {j} / (∫ n : ℕ, (n : ℝ) ∂μ) := by
  have he : eligible ∩ Prod.fst ⁻¹' {j} = {j} ×ˢ (Finset.range j : Set ℕ) := by
    ext ⟨x,y⟩
    simp [eligible]
    grind
  rw [observed, measureReal_def, Measure.map_apply measurable_fst (measurableSet_singleton _),
    individuals,cond_apply eligible_measurable,he,Measure.prod_prod,Measure.count_apply_finset,
    total_eq_mean μ hi, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le]
  simp [measureReal_def]
  ring

end LeanQueueingTheory.Queue.BatchSize
