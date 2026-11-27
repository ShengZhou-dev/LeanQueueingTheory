import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Locally finite event epochs and measurable counts -/
namespace LeanQueueingTheory.ContinuousTime
open MeasureTheory Set
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Locally finite, infinite, simple streams of arrival or departure epochs.
For level observations only the order of the epochs matters. -/
structure Epochs where
  time : ℕ → ℝ
  ordered : StrictMono time
  unbounded : ∀ t, ∃ j, t < time j

namespace Epochs
noncomputable def count (e : Epochs) (t : ℝ) := Nat.find (e.unbounded t)

theorem count_le (e : Epochs) (t : ℝ) (j : ℕ) : e.count t ≤ j ↔ t < e.time j :=
  ⟨fun h => (Nat.find_spec (e.unbounded t)).trans_le (e.ordered.monotone h),
    fun h => Nat.find_min' _ h⟩

theorem count_mono (e : Epochs) : Monotone e.count := by
  intro s t hst
  exact (e.count_le s _).mpr (hst.trans_lt ((e.count_le t _).mp le_rfl))

/-- A locally finite stream has a constant count from an observation until
the next epoch. This also covers observations exactly at an epoch. -/
theorem count_right_continuous (e : Epochs) (t : ℝ) : ContinuousWithinAt e.count (Ici t) t := by
  have next := (e.count_le t _).mp (le_refl (e.count t))
  apply (continuousWithinAt_const (b := e.count t)).congr_of_eventuallyEq
  filter_upwards [self_mem_nhdsWithin (s := Ici t), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds next)] with u hu hnext
  exact le_antisymm ((e.count_le u _).mpr hnext) (e.count_mono hu)
  rfl

/-- Random epoch counts are measurable from the event times alone. -/
theorem measurable_count {e : Ω → Epochs} (he : ∀ j, Measurable (fun ω => (e ω).time j))
    {t : Ω → ℝ} (ht : Measurable t) : Measurable (fun ω => (e ω).count (t ω)) := by
  apply measurable_of_Iic
  intro j
  simpa only [Set.preimage, Set.mem_Iic, count_le] using measurableSet_lt ht (he j)

end Epochs
end LeanQueueingTheory.ContinuousTime
