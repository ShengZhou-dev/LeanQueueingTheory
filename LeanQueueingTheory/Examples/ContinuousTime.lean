import LeanQueueingTheory.ContinuousTime.Little
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! End-to-end continuous-time examples and boundary checks. -/
namespace LeanQueueingTheory.Examples.ContinuousTime

open MeasureTheory Set Filter Topology
open LeanQueueingTheory.ContinuousTime
open scoped BigOperators

/-- A D/D/1 path: customer `n` arrives at `n` and leaves at `n + 1`. -/
def periodic : SamplePath where
  arrival n := n
  departure n := (n : ℝ) + 1
  arrival_nonneg n := Nat.cast_nonneg n
  arrival_le_departure _ := le_add_of_nonneg_right zero_le_one
  finite_arrivals T := (Set.finite_le_nat ⌊T⌋₊).subset (fun _ hn => Nat.le_floor hn)

theorem periodic_arrived {T : ℝ} (hT : 0 ≤ T) :
    periodic.arrived T = Finset.range (⌊T⌋₊ + 1) := by
  ext n
  simp only [SamplePath.mem_arrived, periodic, Finset.mem_range, Nat.lt_succ_iff]
  exact (Nat.le_floor_iff hT).symm

theorem periodic_sojourn (n : ℕ) : periodic.sojourn n = 1 := by
  simp [SamplePath.sojourn, periodic]

/-- Exactly one customer is present at every nonnegative time, including integer endpoints. -/
theorem periodic_population {T : ℝ} (hT : 0 ≤ T) : periodic.population T = 1 := by
  unfold SamplePath.population cohortPopulation
  rw [periodic_arrived hT]
  have hmem : ⌊T⌋₊ ∈ Finset.range (⌊T⌋₊ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  rw [Finset.sum_eq_single_of_mem ⌊T⌋₊ hmem]
  · exact Set.indicator_of_mem (show T ∈ Ico (⌊T⌋₊ : ℝ) ((⌊T⌋₊ : ℝ) + 1) from
      ⟨Nat.floor_le hT, Nat.lt_floor_add_one T⟩) _
  · intro n hn hne
    have hnlt : n < ⌊T⌋₊ := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hne
    have hncast : (n : ℝ) + 1 ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast hnlt
    have hd : (n : ℝ) + 1 ≤ T := hncast.trans (Nat.floor_le hT)
    exact Set.indicator_of_notMem (show T ∉ Ico (n : ℝ) ((n : ℝ) + 1) from
      fun h => (not_lt_of_ge hd) h.2) _

theorem periodic_mean {T : ℝ} (hT : 0 ≤ T) : periodic.meanSojourn T = 1 := by
  unfold SamplePath.meanSojourn SamplePath.totalSojourn
  simp only [periodic_sojourn, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [periodic_arrived hT, Finset.card_range]
  exact div_self (by exact_mod_cast Nat.succ_ne_zero ⌊T⌋₊)

theorem periodic_arrivalRate_limit : Tendsto periodic.arrivalRate atTop (𝓝 1) := by
  have h : Tendsto (fun T : ℝ => ((⌊T⌋₊ : ℝ) + 1) / T) atTop (𝓝 1) := by
    simpa [add_div] using (tendsto_nat_floor_div_atTop (R := ℝ)).add
      (tendsto_id.const_div_atTop (1 : ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp [SamplePath.arrivalRate, periodic_arrived hT]

theorem periodic_population_sublinear :
    Tendsto (fun T => periodic.population T / T) atTop (𝓝 0) := by
  apply (tendsto_id.const_div_atTop (1 : ℝ)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [periodic_population hT]
  rfl

/-- Both input limits and boundary control are discharged for an actual infinite path. -/
theorem periodic_little : Tendsto (fun T => periodic.area T / T) atTop (𝓝 1) := by
  have hm : Tendsto periodic.meanSojourn atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (periodic_mean hT).symm
  simpa only [mul_one] using periodic.little_of_bounded_sojourn periodic_arrivalRate_limit
    hm zero_le_one (fun n => (periodic_sojourn n).le) periodic_population_sublinear

/-- A customer spanning both window boundaries contributes only its intersection length. -/
example : ∫ t in Ico (0 : ℝ) 3, present (-1) 10 t = 3 := by
  rw [integral_present]
  norm_num [clippedTime]

/-- An empty observation window has zero area. -/
example : ∫ t in Ico (0 : ℝ) 0, present 0 10 t = 0 := by simp

/-- Zero-duration service creates no positive-time presence. -/
example (a T : ℝ) : ∫ t in Ico 0 T, present a a t = 0 := by
  simp [present]

/-- The right boundary cannot be dropped even in this deterministic stable queue. -/
example : periodic.area (1 / 2) + periodic.residual (1 / 2) = periodic.totalSojourn (1 / 2) :=
  periodic.area_add_residual _

example : periodic.residual (1 / 2) = 1 / 2 := by
  unfold SamplePath.residual
  rw [periodic_arrived (by norm_num)]
  rw [show ⌊(1 / 2 : ℝ)⌋₊ = 0 from Nat.floor_eq_zero.mpr (by norm_num)]
  norm_num [periodic]

end LeanQueueingTheory.Examples.ContinuousTime
