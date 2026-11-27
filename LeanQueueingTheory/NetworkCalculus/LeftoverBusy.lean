import LeanQueueingTheory.NetworkCalculus.Leftover
import LeanQueueingTheory.NetworkCalculus.DelayExample

/-! # Positive-part residual service and the start of the backlogged interval -/
namespace LeanQueueingTheory.NetworkCalculus
open scoped NNReal ENNReal

/-- At each horizon one can start at an empty system and certify the
aggregate service supplied since then. A strict service curve supplies
this bound during a backlogged interval. -/
theorem leftover_busy {A B D E α β : Curve}
    (ha : Arrival B α) (hc : E ≤ B) (hf : ∀ t, B t ≠ ⊤)
    (busy : ∀ t, ∃ u v, u+v=t ∧ A u ≤ D t ∧ A u+B u+β v ≤ D t+E t) :
    conv A (fun v => β v-α v) ≤ D := by
  intro t
  obtain ⟨u,v,eq,hu,hs⟩ := busy t
  rw [←eq] at *
  refine (conv_le _ _ u v).trans ?_
  by_cases h : β v ≤ α v
  · simpa [tsub_eq_zero_of_le h] using hu
  have ab : α v ≤ β v := le_of_not_ge h
  by_cases inf : α v = ⊤
  · simp_all
  apply ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.mpr ⟨hf u,inf⟩)
  calc
    A u+(β v-α v)+(B u+α v) = A u+B u+((β v-α v)+α v) := by ac_rfl
    _ = A u+B u+β v := by rw [tsub_add_cancel_of_le ab]
    _ ≤ D (u+v)+E (u+v) := hs
    _ ≤ D (u+v)+(B u+α v) := add_le_add le_rfl ((hc _).trans (ha.2 _ _))

namespace LeftoverExample
open DelayExample
noncomputable def guarantee : Curve := fun t => if 2 ≤ t then 2 else 0
noncomputable def combined : Curve := fun t => packet 1 t+packet 3 t

theorem cross_input : Arrival (packet 3) (fun _ => 1) := by
  refine ⟨monotone_const,fun u v => ?_⟩
  have h : packet 3 (u+v) ≤ 1 := by unfold packet; split <;> simp
  exact h.trans le_add_self

theorem aggregated : Service combined (fun t => packet 5 t+packet 3 t) guarantee := by
  refine ⟨?_,by norm_num [guarantee],fun t => ?_⟩
  · intro u v h
    simp only [guarantee]
    split_ifs <;> first | rfl | exact zero_le | linarith
  by_cases h : t<3
  · have split : t/3 + 2*t/3 = t := by ring
    have a : ¬1 ≤ t/3 := by linarith
    have b : ¬3 ≤ t/3 := by linarith
    have c : ¬2 ≤ 2*t/3 := by linarith
    have e := conv_le combined guarantee (t/3) (2*t/3)
    rw [split] at e
    exact e.trans (by simp [combined,packet,guarantee,a,b,c])
  by_cases h' : t<5
  · have split : 3*t/5 + 2*t/5 = t := by ring
    have a : ¬3 ≤ 3*t/5 := by linarith
    have b : ¬2 ≤ 2*t/5 := by linarith
    have e := conv_le combined guarantee (3*t/5) (2*t/5)
    rw [split] at e
    refine e.trans ?_
    simp [combined,packet,guarantee,a,b,le_of_not_gt h,not_le.mpr h']
    split <;> simp
  · have e := conv_le combined guarantee t 0
    simpa [combined,guarantee,packet,le_of_not_gt h',le_of_not_gt h,show 1 ≤ t by linarith] using e

/-- At time four the tagged packet is present, aggregate service holds,
and residual min-plus convolution demands at least one tagged departure. -/
theorem printed_fails :
    packet 5 4 < conv (packet 1) (fun v => guarantee v-1) 4 := by
  calc
    packet 5 4 < (1:ℝ≥0∞) := by norm_num [packet]
    _ ≤ conv (packet 1) (fun v => guarantee v-1) 4 := by
      apply le_conv
      intro u v e
      by_cases hu : 1 ≤ u
      · simp [packet,hu]
      · have hv : 2 ≤ v := by linarith
        simp only [packet,if_neg hu,guarantee,if_pos hv,zero_add]
        rw [show (2:ℝ≥0∞) = 1+1 by norm_num,ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

theorem residual_monotone : Monotone (fun v => guarantee v-1) := fun _ _ h =>
  tsub_le_tsub_right (aggregated.1 h) _
end LeftoverExample
end LeanQueueingTheory.NetworkCalculus
