import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exponential lifetimes: course §2.2.2, equations (2.2.16)--(2.2.18)

The parameter is a strictly positive **rate**. The probabilities below are
evaluated on Mathlib's actual exponential measure, including the conditioned
measure; memorylessness is not merely an identity for a user-supplied tail.
-/
namespace LeanQueueingTheory.Probability.Exponential

open MeasureTheory ProbabilityTheory Set

/-- The survival probability of an exponential lifetime. -/
theorem survival {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t) :
    (expMeasure rate).real (Ioi t) = Real.exp (-(rate * t)) := by
  let := isProbabilityMeasure_expMeasure hrate
  have h := probReal_compl_eq_one_sub (μ := expMeasure rate) (s := Iic t) measurableSet_Iic
  rw [compl_Iic, ← cdf_eq_real, cdf_expMeasure_eq hrate, if_pos ht] at h
  linarith

/-- Survival beyond two successive intervals factors exactly. -/
theorem survival_add {rate s t : ℝ} (hrate : 0 < rate) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure rate).real (Ioi (s + t)) =
      (expMeasure rate).real (Ioi s) * (expMeasure rate).real (Ioi t) := by
  rw [survival hrate (add_nonneg hs ht), survival hrate hs, survival hrate ht]
  rw [mul_add, neg_add, Real.exp_add]

/-- The conditioning event has positive probability for every finite elapsed time. -/
theorem survival_pos {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t) :
    0 < (expMeasure rate).real (Ioi t) := by
  rw [survival hrate ht]
  exact Real.exp_pos _

/-- Memorylessness stated using the conditional probability measure. -/
theorem memoryless {rate s t : ℝ} (hrate : 0 < rate) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (cond (expMeasure rate) (Ioi s)).real (Ioi (s + t)) =
      (expMeasure rate).real (Ioi t) := by
  have hinter : Ioi s ∩ Ioi (s + t) = Ioi (s + t) :=
    inter_eq_right.mpr (Ioi_subset_Ioi (le_add_of_nonneg_right ht))
  rw [measureReal_def, cond_apply measurableSet_Ioi, hinter, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  change ((expMeasure rate).real (Ioi s))⁻¹ *
    (expMeasure rate).real (Ioi (s + t)) = _
  rw [survival_add hrate hs ht, ← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt (survival_pos hrate hs)), one_mul]

end LeanQueueingTheory.Probability.Exponential
