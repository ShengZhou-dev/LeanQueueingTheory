import LeanQueueingTheory.ContinuousTime.Epochs
import LeanQueueingTheory.ContinuousTime.EquilibriumInterval
import Mathlib.Tactic.Linarith

/-! # Recurrence times of an ordinary renewal observed at a deterministic time -/
namespace LeanQueueingTheory.ContinuousTime
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace Epochs

/-- Age since the last arrival, with the ordinary renewal initialized at time zero. -/
noncomputable def age (e : Epochs) (t : ℝ) : ℝ :=
  match e.count t with
  | 0 => t
  | n + 1 => t - e.time n

/-- Time to the first epoch strictly after the observation. -/
noncomputable def residualLifetime (e : Epochs) (t : ℝ) : ℝ := e.time (e.count t) - t

/-- An ordinary renewal whose interarrivals are all one. -/
def unitRenewal : Epochs where
  time n := (n : ℝ) + 1
  ordered := fun _ _ h => add_lt_add_left (Nat.cast_lt.mpr h) _
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, by linarith⟩

theorem unit_count (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    unitRenewal.count (n + u) = n := by
  apply le_antisymm ((unitRenewal.count_le _ _).mpr (by change _ < (n : ℝ) + 1; linarith))
  by_contra! h
  have hnext := (unitRenewal.count_le (n+u) _).mp le_rfl
  change (n : ℝ) + u < (unitRenewal.count (n+u) : ℝ) + 1 at hnext
  exact (not_lt_of_ge (by exact_mod_cast Nat.succ_le_iff.mpr h :
    (unitRenewal.count (n+u) : ℝ) + 1 ≤ n)) (by linarith)

theorem unit_recurrence (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    unitRenewal.age (n+u) = u ∧ unitRenewal.residualLifetime (n+u) = 1-u := by
  simp only [age, residualLifetime, unit_count n hu hu']
  constructor
  · cases n <;> simp [unitRenewal]
  · change (n : ℝ) + 1 - (n + u) = _
    ring

theorem no_limit_two_offsets (f : ℝ → ℝ) {u v a b : ℝ} (hab : a ≠ b)
    (hu : ∀ n : ℕ, f (n+u) = a) (hv : ∀ n : ℕ, f (n+v) = b) :
    ¬ ∃ L, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L,h⟩
  have slice (r x : ℝ) (hx : ∀ n : ℕ, f (n+r) = x) : L = x := by
    have ht := h.comp (tendsto_atTop_add_const_right atTop r (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun n => (hx n).symm))
  exact hab ((slice _ _ hu).symm.trans (slice _ _ hv))

/-- In the ordinary unit-gap renewal, neither CDF at one half converges as
the deterministic observation time tends to infinity (textbook theorem 2.4). -/
theorem unit_recurrence_no_limit :
    (¬ ∃ L, Tendsto (fun t => cdf (Measure.dirac (unitRenewal.age t)) (1/2)) atTop (𝓝 L)) ∧
    (¬ ∃ L, Tendsto (fun t => cdf (Measure.dirac (unitRenewal.residualLifetime t)) (1/2)) atTop (𝓝 L)) := by
  have a (n : ℕ) := unit_recurrence n (u := 1/4) (by norm_num) (by norm_num)
  have b (n : ℕ) := unit_recurrence n (u := 3/4) (by norm_num) (by norm_num)
  constructor
  · apply no_limit_two_offsets _ (u := 1/4) (v := 3/4) (a := 1) (b := 0) one_ne_zero
    · intro n
      rw [(a n).1, cdf_eq_real]
      norm_num [Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    · intro n
      rw [(b n).1, cdf_eq_real]
      norm_num [Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
  · apply no_limit_two_offsets _ (u := 1/4) (v := 3/4) (a := 0) (b := 1) zero_ne_one
    · intro n
      rw [(a n).2, cdf_eq_real]
      norm_num [Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    · intro n
      rw [(b n).2, cdf_eq_real]
      norm_num [Measure.real, Measure.dirac_apply' _ measurableSet_Iic]

end Epochs
end LeanQueueingTheory.ContinuousTime
