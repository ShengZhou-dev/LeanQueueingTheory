import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous-time occupation of customer lifetimes

Customers are present on `[arrival, departure)`. The Lebesgue integral over
`[0,T)` equals the sum of the clipped lifetimes, including both window boundaries.
These are deterministic identities, independent of a service discipline.
-/
namespace LeanQueueingTheory.ContinuousTime

open MeasureTheory Set
open scoped BigOperators

/-- The unit contribution of one customer during its half-open lifetime. -/
noncomputable def present (arrival departure t : ℝ) : ℝ :=
  (Ico arrival departure).indicator (fun _ => 1) t

/-- Length of a customer's lifetime intersected with the observation window. -/
noncomputable def clippedTime (arrival departure T : ℝ) : ℝ :=
  max (min T departure - max 0 arrival) 0

/-- A customer indicator is integrable on every bounded observation window. -/
theorem integrableOn_present (arrival departure T : ℝ) :
    IntegrableOn (present arrival departure) (Ico 0 T) := by
  unfold present
  exact (integrableOn_const (by simp [Real.volume_Ico]) :
    IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico 0 T) volume).indicator measurableSet_Ico

/-- The exact finite-window area of a single customer's presence indicator. -/
theorem integral_present (arrival departure T : ℝ) :
    ∫ t in Ico 0 T, present arrival departure t = clippedTime arrival departure T := by
  unfold present clippedTime
  rw [setIntegral_indicator measurableSet_Ico, Ico_inter_Ico, setIntegral_const]
  simp [Real.volume_real_Ico]

/-- Population of a finite cohort, with explicit arrival and departure endpoints. -/
noncomputable def cohortPopulation {Customer : Type*} (s : Finset Customer)
    (arrival departure : Customer → ℝ) (t : ℝ) : ℝ :=
  ∑ c ∈ s, present (arrival c) (departure c) t

/-- Integrating population counts customer-time, with no probability assumptions. -/
theorem integral_cohortPopulation {Customer : Type*} (s : Finset Customer)
    (arrival departure : Customer → ℝ) (T : ℝ) :
    ∫ t in Ico 0 T, cohortPopulation s arrival departure t =
      ∑ c ∈ s, clippedTime (arrival c) (departure c) T := by
  unfold cohortPopulation
  rw [integral_finsetSum s (fun c _ => integrableOn_present (arrival c) (departure c) T)]
  exact Finset.sum_congr rfl (fun c _ => integral_present (arrival c) (departure c) T)

/-- For an arrival within the window, clipping only removes future residence. -/
theorem clippedTime_add_residual {arrival departure T : ℝ}
    (ha : 0 ≤ arrival) (hT : arrival ≤ T) (hd : arrival ≤ departure) :
    clippedTime arrival departure T + max (departure - T) 0 = departure - arrival := by
  unfold clippedTime
  rw [max_eq_right ha, max_eq_left (sub_nonneg.mpr (le_min hT hd))]
  rcases le_total departure T with h | h
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring

end LeanQueueingTheory.ContinuousTime
