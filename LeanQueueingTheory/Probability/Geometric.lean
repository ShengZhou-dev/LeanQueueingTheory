import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric convention bridge for course definition 2.10

The textbook uses the failure probability and distinguishes trials until success
(support starting at one) from failures before success (support starting at zero).
Mathlib uses the success probability and zero-based failures. Both actual measures
and their first moments are connected here. The endpoint failure = 0 is included;
failure = 1 is excluded so that success occurs with probability one.
-/
namespace LeanQueueingTheory.Probability.Geometric

open MeasureTheory ProbabilityTheory

structure Parameters where
  failure : ℝ
  failure_nonneg : 0 ≤ failure
  failure_lt_one : failure < 1

def Parameters.success (p : Parameters) : unitInterval :=
  ⟨1 - p.failure, ⟨sub_nonneg.mpr p.failure_lt_one.le, sub_le_self _ p.failure_nonneg⟩⟩

theorem Parameters.success_ne_zero (p : Parameters) : p.success ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  change 1 - p.failure = 0 at h'
  exact (sub_pos.mpr p.failure_lt_one).ne' h'

noncomputable def failures (p : Parameters) : Measure ℕ := geometricMeasure p.success

noncomputable def trials (p : Parameters) : Measure ℕ := (failures p).map Nat.succ

instance (p : Parameters) : IsProbabilityMeasure (failures p) :=
  inferInstanceAs (IsProbabilityMeasure (geometricMeasure p.success))

instance (p : Parameters) : IsProbabilityMeasure (trials p) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

theorem failures_mass (p : Parameters) (n : ℕ) :
    (failures p).real {n} = (1 - p.failure) * p.failure ^ n := by
  rw [failures, geometricMeasure_real_singleton p.success_ne_zero]
  simp [Parameters.success, mul_comm]

theorem trials_mass_succ (p : Parameters) (n : ℕ) :
    (trials p).real {n + 1} = (1 - p.failure) * p.failure ^ n := by
  rw [trials, map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : Nat.succ ⁻¹' {n + 1} = {n} := by ext k; simp
  rw [he, failures_mass]

theorem trials_mass_zero (p : Parameters) : (trials p).real {0} = 0 := by
  rw [trials, map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : Nat.succ ⁻¹' {0} = (∅ : Set ℕ) := by ext k; simp
  rw [he, measureReal_empty]

theorem hasSum_mass (p : Parameters) :
    HasSum (fun n : ℕ => (1 - p.failure) * p.failure ^ n) 1 := by
  simpa [Parameters.success, mul_comm] using hasSum_one_geometricMeasure p.success_ne_zero

theorem hasSum_firstMoment (p : Parameters) :
    HasSum (fun n : ℕ => (n : ℝ) * ((1 - p.failure) * p.failure ^ n))
      (p.failure / (1 - p.failure)) := by
  have hn : ‖p.failure‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg p.failure_nonneg] using p.failure_lt_one
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - p.failure)
  have hd : 1 - p.failure ≠ 0 := ne_of_gt (sub_pos.mpr p.failure_lt_one)
  convert! h using 1
  · ext n
    ring
  · field_simp

theorem integrable_failures (p : Parameters) :
    Integrable (fun n : ℕ => (n : ℝ)) (failures p) := by
  rw [failures, integrable_geometricMeasure_iff p.success_ne_zero]
  simpa [Parameters.success, mul_comm, mul_left_comm, mul_assoc] using
    (hasSum_firstMoment p).summable

theorem mean_failures (p : Parameters) :
    ∫ n : ℕ, (n : ℝ) ∂failures p = p.failure / (1 - p.failure) := by
  rw [failures, integral_geometricMeasure p.success_ne_zero]
  simpa [Parameters.success, mul_comm, mul_left_comm, mul_assoc] using
    (hasSum_firstMoment p).tsum_eq

theorem mean_trials (p : Parameters) :
    ∫ n : ℕ, (n : ℝ) ∂trials p = 1 / (1 - p.failure) := by
  rw [trials, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Nat.cast_succ]
  rw [integral_add (integrable_failures p) (integrable_const 1), integral_const,
    probReal_univ, one_smul, mean_failures]
  have hd : 1 - p.failure ≠ 0 := ne_of_gt (sub_pos.mpr p.failure_lt_one)
  field_simp
  ring

end LeanQueueingTheory.Probability.Geometric
