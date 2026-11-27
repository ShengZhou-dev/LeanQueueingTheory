import LeanQueueingTheory.ContinuousTime.Occupancy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Locally finite continuous-time queueing sample paths

The system has no customers before time zero. Every indexed customer has a finite
arrival and departure time; only finitely many arrive in any bounded time interval.
The population is derived from those lifetimes, not supplied as a model assumption.
No FCFS, Markov, independence or stationarity assumption is used.
-/
namespace LeanQueueingTheory.ContinuousTime

open MeasureTheory Set
open scoped BigOperators

/-- A non-explosive arrival ledger with finite, causal departure times. -/
structure SamplePath where
  arrival : ℕ → ℝ
  departure : ℕ → ℝ
  arrival_nonneg : ∀ n, 0 ≤ arrival n
  arrival_le_departure : ∀ n, arrival n ≤ departure n
  finite_arrivals : ∀ T : ℝ, {n | arrival n ≤ T}.Finite

namespace SamplePath

/-- The actual finite set of customers arriving by the observation horizon. -/
noncomputable def arrived (q : SamplePath) (T : ℝ) : Finset ℕ :=
  (q.finite_arrivals T).toFinset

@[simp] theorem mem_arrived (q : SamplePath) (T : ℝ) (n : ℕ) :
    n ∈ q.arrived T ↔ q.arrival n ≤ T := Set.Finite.mem_toFinset _

theorem arrived_mono (q : SamplePath) {s t : ℝ} (hst : s ≤ t) :
    q.arrived s ⊆ q.arrived t := by
  intro n hn
  exact (q.mem_arrived t n).mpr (((q.mem_arrived s n).mp hn).trans hst)

/-- Instantaneous number in the system, represented as a real-valued count. -/
noncomputable def population (q : SamplePath) (t : ℝ) : ℝ :=
  cohortPopulation (q.arrived t) q.arrival q.departure t

/-- The locally finite population also equals the countable sum of lifetime indicators. -/
theorem population_eq_tsum (q : SamplePath) (t : ℝ) :
    q.population t = ∑' n, present (q.arrival n) (q.departure n) t := by
  symm
  apply tsum_eq_sum
  intro n hn
  have ha : ¬ q.arrival n ≤ t := by simpa using hn
  exact Set.indicator_of_notMem (fun h => ha h.1) _

/-- The continuous-time population path is a Borel-measurable function. -/
theorem measurable_population (q : SamplePath) : Measurable q.population := by
  simp_rw [show q.population = (fun t => ∑' n, present (q.arrival n) (q.departure n) t)
    from funext q.population_eq_tsum]
  exact Measurable.tsum (fun _ => measurable_const.indicator measurableSet_Ico)

/-- A single fixed finite ledger suffices to describe the whole bounded window. -/
theorem population_eq_cohort (q : SamplePath) {t T : ℝ} (ht : t ≤ T) :
    q.population t = cohortPopulation (q.arrived T) q.arrival q.departure t := by
  unfold population cohortPopulation
  apply Finset.sum_subset (q.arrived_mono ht)
  intro n _ hn
  have ha : ¬ q.arrival n ≤ t := by simpa using hn
  exact Set.indicator_of_notMem (fun h => ha h.1) _

/-- The population process is integrable on every finite nonnegative window. -/
theorem integrableOn_population (q : SamplePath) (T : ℝ) :
    IntegrableOn q.population (Ico 0 T) := by
  have h : IntegrableOn (cohortPopulation (q.arrived T) q.arrival q.departure)
      (Ico 0 T) := by
    exact integrable_finsetSum _ (fun n _ => integrableOn_present _ _ _)
  apply h.congr_fun _ measurableSet_Ico
  intro t ht
  exact (q.population_eq_cohort ht.2.le).symm

/-- Time integral of the actual instantaneous system population. -/
noncomputable def area (q : SamplePath) (T : ℝ) : ℝ :=
  ∫ t in Ico 0 T, q.population t

/-- Completed, full sojourn of a customer, including its time after the horizon. -/
noncomputable def sojourn (q : SamplePath) (n : ℕ) : ℝ := q.departure n - q.arrival n

/-- Total full sojourn of the customers that have arrived by time `T`. -/
noncomputable def totalSojourn (q : SamplePath) (T : ℝ) : ℝ :=
  ∑ n ∈ q.arrived T, q.sojourn n

/-- Unobserved future sojourn of arrived customers: the exact right-boundary error. -/
noncomputable def residual (q : SamplePath) (T : ℝ) : ℝ :=
  ∑ n ∈ q.arrived T, max (q.departure n - T) 0

/-- The population area equals the sum of the observed, clipped customer lifetimes. -/
theorem area_eq_sum_clipped (q : SamplePath) (T : ℝ) :
    q.area T = ∑ n ∈ q.arrived T, clippedTime (q.arrival n) (q.departure n) T := by
  unfold area
  rw [setIntegral_congr_fun measurableSet_Ico
    (fun t ht => q.population_eq_cohort ht.2.le)]
  exact integral_cohortPopulation _ _ _ _

/-- Finite-window conservation of customer-time, with the boundary term proved. -/
theorem area_add_residual (q : SamplePath) (T : ℝ) :
    q.area T + q.residual T = q.totalSojourn T := by
  rw [area_eq_sum_clipped]
  unfold residual totalSojourn sojourn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  exact clippedTime_add_residual (q.arrival_nonneg n) ((q.mem_arrived T n).mp hn)
    (q.arrival_le_departure n)

/-- Arrival rate measured over the window starting at zero. -/
noncomputable def arrivalRate (q : SamplePath) (T : ℝ) : ℝ := (q.arrived T).card / T

/-- Mean full sojourn of arrivals by the horizon; zero for an empty cohort. -/
noncomputable def meanSojourn (q : SamplePath) (T : ℝ) : ℝ :=
  q.totalSojourn T / (q.arrived T).card

/-- Exact normalized finite-window formula, including an empty-arrivals case. -/
theorem average_identity (q : SamplePath) (T : ℝ) :
    q.area T / T = q.arrivalRate T * q.meanSojourn T - q.residual T / T := by
  have ha := q.area_add_residual T
  have product : q.arrivalRate T * q.meanSojourn T = q.totalSojourn T / T := by
    unfold arrivalRate meanSojourn
    by_cases h : (q.arrived T).card = 0
    · have hempty := Finset.card_eq_zero.mp h
      simp [hempty, totalSojourn]
    · have hc : ((q.arrived T).card : ℝ) ≠ 0 := by exact_mod_cast h
      field_simp
  rw [product, ← sub_div]
  congr 1
  linarith

/-- Residual residence is always nonnegative. -/
theorem residual_nonneg (q : SamplePath) (T : ℝ) : 0 ≤ q.residual T :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

/-- Uniformly bounded sojourn bounds the boundary error by current population. -/
theorem residual_le_bound_mul_population (q : SamplePath) {D : ℝ}
    (hD : 0 ≤ D) (hbound : ∀ n, q.sojourn n ≤ D) (T : ℝ) :
    q.residual T ≤ D * q.population T := by
  unfold residual population cohortPopulation
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have ha := (q.mem_arrived T n).mp hn
  have hs := hbound n
  unfold sojourn at hs
  by_cases hd : T < q.departure n
  · rw [present, Set.indicator_of_mem (show T ∈ Ico (q.arrival n) (q.departure n) from ⟨ha, hd⟩), mul_one]
    exact max_le (by linarith) hD
  · rw [present, Set.indicator_of_notMem (show T ∉ Ico (q.arrival n) (q.departure n) from fun h => hd h.2), mul_zero]
    exact max_le (by linarith) le_rfl

end SamplePath
end LeanQueueingTheory.ContinuousTime
