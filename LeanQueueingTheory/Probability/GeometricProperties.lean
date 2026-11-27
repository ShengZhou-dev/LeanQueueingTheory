import LeanQueueingTheory.Probability.Geometric
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Variance

/-! # Geometric variance and memorylessness (course equations 2.2.32--2.2.33)

Both support conventions are covered. Conditioning requires positive failure
probability, since with immediate success a later survival event is null.
-/
namespace LeanQueueingTheory.Probability.Geometric
open MeasureTheory ProbabilityTheory Set

private theorem failure_norm_lt_one (p : Parameters) : ‖p.failure‖ < 1 := by
  simpa [Real.norm_eq_abs, abs_of_nonneg p.failure_nonneg] using p.failure_lt_one

private theorem finite_mass (p : Parameters) (k : ℕ) :
    ∑ n ∈ Finset.range k, (1 - p.failure) * p.failure ^ n = 1 - p.failure ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem failures_survival (p : Parameters) (k : ℕ) :
    (failures p).real (Ici k) = p.failure ^ k := by
  have hc := probReal_compl_eq_one_sub (μ := failures p) (s := Iio k) (by measurability)
  rw [compl_Iio] at hc
  have hr : (Iio k : Set ℕ) = (Finset.range k : Set ℕ) := by ext n; simp
  rw [hc, hr, ← sum_measureReal_singleton]
  simp_rw [failures_mass]
  rw [finite_mass]
  ring

theorem trials_survival (p : Parameters) (k : ℕ) :
    (trials p).real (Ioi k) = p.failure ^ k := by
  rw [trials, map_measureReal_apply (measurable_of_countable _) (by measurability)]
  have he : Nat.succ ⁻¹' Ioi k = Ici k := by ext n; simp
  rw [he, failures_survival]

theorem failures_memoryless (p : Parameters) (hp : 0 < p.failure) (k n : ℕ) :
    (cond (failures p) (Ici k)).real {k + n} = (failures p).real {n} := by
  have hi : Ici k ∩ {k + n} = ({k + n} : Set ℕ) := by ext m; simp
  rw [measureReal_def, cond_apply (by measurability), hi, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  change ((failures p).real (Ici k))⁻¹ * (failures p).real {k + n} = _
  rw [failures_survival, failures_mass, failures_mass, pow_add]
  have h : p.failure ^ k ≠ 0 := pow_ne_zero _ hp.ne'
  field_simp

theorem trials_memoryless (p : Parameters) (hp : 0 < p.failure) (k n : ℕ) :
    (cond (trials p) (Ioi k)).real {k + (n + 1)} = (trials p).real {n + 1} := by
  have hi : Ioi k ∩ {k + (n + 1)} = ({k + (n + 1)} : Set ℕ) := by
    ext m; simp
  rw [measureReal_def, cond_apply (by measurability), hi, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  change ((trials p).real (Ioi k))⁻¹ * (trials p).real {k + (n + 1)} = _
  rw [trials_survival, ← Nat.add_assoc, trials_mass_succ, trials_mass_succ, pow_add]
  have h : p.failure ^ k ≠ 0 := pow_ne_zero _ hp.ne'
  field_simp

theorem failures_memoryless_tail (p : Parameters) (hp : 0 < p.failure) (k n : ℕ) :
    (cond (failures p) (Ici k)).real (Ici (k + n)) = (failures p).real (Ici n) := by
  have hi : Ici k ∩ Ici (k + n) = (Ici (k + n) : Set ℕ) :=
    inter_eq_right.mpr (Ici_subset_Ici.mpr (Nat.le_add_right k n))
  rw [measureReal_def, cond_apply (by measurability), hi, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  change ((failures p).real (Ici k))⁻¹ * (failures p).real (Ici (k + n)) = _
  rw [failures_survival, failures_survival, failures_survival, pow_add,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), one_mul]

theorem trials_memoryless_tail (p : Parameters) (hp : 0 < p.failure) (k n : ℕ) :
    (cond (trials p) (Ioi k)).real (Ioi (k + n)) = (trials p).real (Ioi n) := by
  have hi : Ioi k ∩ Ioi (k + n) = (Ioi (k + n) : Set ℕ) :=
    inter_eq_right.mpr (Ioi_subset_Ioi (Nat.le_add_right k n))
  rw [measureReal_def, cond_apply (by measurability), hi, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  change ((trials p).real (Ioi k))⁻¹ * (trials p).real (Ioi (k + n)) = _
  rw [trials_survival, trials_survival, trials_survival, pow_add,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), one_mul]

theorem integrable_failures_sq (p : Parameters) :
    Integrable (fun n : ℕ => (n : ℝ)^2) (failures p) := by
  rw [failures, integrable_geometricMeasure_iff p.success_ne_zero]
  have h := (summable_pow_mul_geometric_of_norm_lt_one 2 (failure_norm_lt_one p)).mul_left
    (1 - p.failure)
  simpa [Parameters.success, mul_comm, mul_left_comm, mul_assoc] using h

theorem secondMoment_failures (p : Parameters) :
    ∫ n : ℕ, (n : ℝ)^2 ∂failures p = p.failure * (1 + p.failure) / (1 - p.failure)^2 := by
  let mass : ℕ → ℝ := fun n => (1 - p.failure) * p.failure ^ n
  let S : ℝ := ∑' n : ℕ, (n : ℝ)^2 * mass n
  have hS : Summable (fun n : ℕ => (n : ℝ)^2 * mass n) := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 2 (failure_norm_lt_one p)).mul_left
      (1 - p.failure)
    simpa [mass, mul_comm, mul_left_comm, mul_assoc] using h
  have hshift : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^2 * mass (n + 1)) S := by
    simpa [mass] using (hasSum_nat_add_iff' 1).mpr hS.hasSum
  have hrec : S = p.failure * (S + 2 * (p.failure / (1 - p.failure)) + 1) := by
    apply hshift.unique
    convert! ((hS.hasSum.add ((hasSum_firstMoment p).mul_left 2)).add
      (hasSum_mass p)).mul_left p.failure using 1
    ext n
    simp only [mass, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hd : 1 - p.failure ≠ 0 := (sub_pos.mpr p.failure_lt_one).ne'
  have hs : S = p.failure * (1 + p.failure) / (1 - p.failure)^2 := by
    field_simp at hrec ⊢
    nlinarith [hrec]
  rw [failures, integral_geometricMeasure p.success_ne_zero]
  convert! hs using 1
  simp only [S, mass, Parameters.success, smul_eq_mul]
  congr 1
  ext n
  simp
  ring

theorem variance_failures (p : Parameters) :
    variance (fun n : ℕ => (n : ℝ)) (failures p) = p.failure / (1 - p.failure)^2 := by
  have hm : MemLp (fun n : ℕ => (n : ℝ)) 2 (failures p) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      (integrable_failures_sq p)
  rw [variance_eq_sub hm]
  change (∫ n : ℕ, (n : ℝ)^2 ∂failures p) - (∫ n : ℕ, (n : ℝ) ∂failures p)^2 = _
  rw [secondMoment_failures, mean_failures]
  have hd : 1 - p.failure ≠ 0 := (sub_pos.mpr p.failure_lt_one).ne'
  field_simp
  ring

theorem variance_trials (p : Parameters) :
    variance (fun n : ℕ => (n : ℝ)) (trials p) = p.failure / (1 - p.failure)^2 := by
  rw [trials, variance_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable]
  simp only [Function.comp_def, Nat.cast_succ]
  rw [variance_add_const (measurable_of_countable _).aestronglyMeasurable, variance_failures]

end LeanQueueingTheory.Probability.Geometric
