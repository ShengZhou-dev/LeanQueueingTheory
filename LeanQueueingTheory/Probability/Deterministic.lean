import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Variance

/-! # Deterministic lifetimes (course definition 2.1)

The point mass is an actual probability measure. The `duration = 1 / rate`
parametrization is available by substitution; no division by a zero rate is needed.
-/
namespace LeanQueueingTheory.Probability.Deterministic
open MeasureTheory ProbabilityTheory Set

noncomputable def law (duration : ℝ) : Measure ℝ := Measure.dirac duration

instance (duration : ℝ) : IsProbabilityMeasure (law duration) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.dirac duration))

theorem cdf_eq (duration t : ℝ) :
    cdf (law duration) t = if duration ≤ t then 1 else 0 := by
  rw [cdf_eq_real]
  by_cases h : duration ≤ t <;> simp [law, measureReal_def, Measure.dirac_apply', h]

theorem integrable_power (duration : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (law duration) := by
  exact integrable_dirac (by finiteness)

theorem moment (duration : ℝ) (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂law duration = duration ^ n := by simp [law]

theorem mean (duration : ℝ) : ∫ x : ℝ, x ∂law duration = duration := by simp [law]

theorem variance_eq_zero (duration : ℝ) :
    variance (fun x : ℝ => x) (law duration) = 0 := variance_dirac duration

end LeanQueueingTheory.Probability.Deterministic
