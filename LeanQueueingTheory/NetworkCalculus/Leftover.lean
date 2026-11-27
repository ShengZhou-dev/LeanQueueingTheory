import LeanQueueingTheory.NetworkCalculus.Stochastic

/-! # Leftover service from an aggregate and a cross-traffic envelope -/
namespace LeanQueueingTheory.NetworkCalculus
open MeasureTheory
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- When the aggregate curve dominates the cross envelope, deficits of the
individual service are bounded by the sum of the two aggregate deficits. -/
theorem leftover_at {A B D E α β : Curve} {t : ℝ≥0} {x y : ℝ≥0∞}
    (hab : α ≤ β) (hf : B t ≠ ⊤) (hc : E t ≤ B t)
    (ha : ∀ u v, u+v=t → B t ≤ x + (B u + α v))
    (hs : conv (fun u => A u+B u) β t ≤ y+(D t+E t)) :
    conv A (fun u => β u-α u) t ≤ (x+y)+D t := by
  let L := conv A (fun v => β v - α v) t
  have transfer : L + B t ≤ conv (fun u => A u+B u) β t + x := by
    apply tsub_le_iff_right.mp
    apply le_conv
    intro u v huv
    apply tsub_le_iff_right.mpr
    have hL : L ≤ A u + (β v - α v) := by
      simpa only [L, ←huv] using conv_le A (fun z => β z - α z) u v
    calc
      _ ≤ (A u + (β v - α v)) + (x + (B u + α v)) := add_le_add hL (ha u v huv)
      _ = (A u + B u) + ((β v - α v)+α v) + x := by ac_rfl
      _ = _ := by rw [tsub_add_cancel_of_le (hab v)]
  apply ENNReal.le_of_add_le_add_right hf
  calc
    _ ≤ _ := transfer
    _ ≤ (y+(D t+B t))+x := add_le_add (hs.trans (add_le_add le_rfl (add_le_add le_rfl hc))) le_rfl
    _ = _ := by ac_rfl

theorem leftover_service {A B D E α β : Curve} (hab : α ≤ β) (hf : ∀ t, B t ≠ ⊤)
    (hc : E ≤ B) (ha : Arrival B α) (hs : Service (fun u => A u+B u) (fun u => D u+E u) β)
    (hm : Monotone (fun u => β u-α u)) : Service A D (fun u => β u-α u) := by
  refine ⟨hm, by simp [hs.2.1], fun t => ?_⟩
  have hh := leftover_at (A := A) (D := D) (x := 0) (y := 0) hab (hf t) (hc t)
    (fun u v huv => by rw [←huv,zero_add]; exact ha.2 u v)
    (by simpa only [zero_add] using hs.2.2 t)
  simpa using hh

/-- Weak aggregate service and a v.b.c. arrival curve suffice. Tail bounds
need not be independent. The time horizon is fixed before the probability. -/
theorem stochastic_leftover {P : Measure Ω} {A B D E : Flow Ω} {α β f g : Curve}
    (hab : α ≤ β) (hf : ∀ ω t, B ω t ≠ ⊤) (hc : ∀ ω, E ω ≤ B ω)
    (ha : VBC P B α f)
    (hs : WeakService P (fun ω t => A ω t+B ω t) (fun ω t => D ω t+E ω t) β g) :
    WeakService P A D (fun u => β u-α u) (conv f g) := by
  intro t
  apply tail_add (ha t) (hs t)
  intro ω
  exact tsub_le_iff_right.mpr (leftover_at hab (hf ω t) (hc ω t)
    (virtual_le.mp (le_refl (virtual (B ω) α t))) (tsub_le_iff_right.mp le_rfl))

end LeanQueueingTheory.NetworkCalculus
