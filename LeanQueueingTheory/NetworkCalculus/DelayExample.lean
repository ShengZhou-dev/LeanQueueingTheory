import LeanQueueingTheory.NetworkCalculus.Stochastic
import Mathlib.MeasureTheory.Measure.Dirac

/-! # A single-packet counterexample to the stochastic delay statement 8.12
A packet arrives at time one and departs at five. A unit of permitted vertical
service error can hide this packet even after its nominal service is complete.
-/
namespace LeanQueueingTheory.NetworkCalculus.DelayExample
open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def packet (s : ℝ≥0) : Curve := fun t => if s ≤ t then 1 else 0
noncomputable def speed : Curve := fun t => (t : ℝ≥0∞)
noncomputable def errorTail : Curve := fun x => if x < 1 then 1 else 0
noncomputable def prob : Measure Unit := Measure.dirac ()
instance : IsProbabilityMeasure prob := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))

theorem packet_monotone (s : ℝ≥0) : Monotone (packet s) := by
  intro u v huv
  simp only [packet]
  split_ifs <;> first | exact le_rfl | exact zero_le | grind

theorem tail_antitone : Antitone errorTail := by
  intro u v huv
  simp only [errorTail]
  split_ifs <;> first | exact le_rfl | exact zero_le | grind

theorem input : VBC prob (fun _ => packet 1) (fun _ => 1) (fun _ => 0) := by
  intro t x
  have hb : virtual (packet 1) (fun _ => 1) t ≤ 0 := by
    apply virtual_le.mpr
    intro u v _
    have hh : packet 1 t ≤ 1 := by simp [packet]; split_ifs <;> simp
    exact hh.trans (by simp)
  have he : {_ω : Unit | (x : ℝ≥0∞) < virtual (packet 1) (fun _ => 1) t} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ => not_lt_of_ge (hb.trans zero_le)
  change prob _ ≤ _
  rw [he,measure_empty]

theorem server : PathService prob (fun _ => packet 1) (fun _ => packet 5) speed errorTail := by
  intro t x
  by_cases hh : x < 1
  · simpa [errorTail,hh] using (prob_le_one (μ := prob) (s := {_ω : Unit | (x : ℝ≥0∞) < serviceDebt (packet 1) (packet 5) speed t}))
  · have hb : serviceDebt (packet 1) (packet 5) speed t ≤ 1 := by
      apply debt_le.mpr
      intro u _
      have H : conv (packet 1) speed u ≤ packet 1 u := by simpa [speed] using conv_le (packet 1) speed u 0
      exact H.trans ((show packet 1 u ≤ 1 by unfold packet; split_ifs <;> simp).trans le_self_add)
    have hx : (1 : ℝ≥0∞) ≤ x := by exact_mod_cast le_of_not_gt hh
    have he : {_ω : Unit | (x : ℝ≥0∞) < serviceDebt (packet 1) (packet 5) speed t} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ => not_lt_of_ge (hb.trans hx)
    change prob _ ≤ _
    rw [he,measure_empty]
    exact zero_le

theorem horizontal_le_two : horizontal (fun _ => 1+1) speed ≤ 2 := by
  apply iSup_le
  intro t
  have hh : (1:ℝ≥0∞)+1 ≤ speed (t+2) := by
    simp only [speed,ENNReal.coe_add,ENNReal.coe_ofNat,one_add_one_eq_two]
    exact le_add_self
  exact iInf_le_of_le ⟨2,hh⟩ (by norm_num)

theorem actual_delay : delay (packet 1) (packet 5) 1 = 4 := by
  apply le_antisymm
  · exact iInf_le_of_le ⟨4,by norm_num [packet]⟩ (by norm_num)
  · apply le_iInf
    rintro ⟨u,hu⟩
    change packet 1 1 ≤ packet 5 (1+u) at hu
    by_contra! hn
    have h₀ : u < 4 := by exact_mod_cast hn
    have h₁ : ¬5 ≤ 1+u := by linarith
    simp [packet,h₁] at hu

theorem convolution_zero : conv (fun _ => 0) errorTail 1 = 0 := by
  exact le_zero_iff.mp (by simpa [errorTail] using conv_le (fun _ => 0) errorTail 0 1)

/-- The hypotheses of the printed delay inequality hold on a probability-one
sample. Its claimed upper bound at x=1 is zero, while its event has mass one. -/
theorem printed_delay_fails :
    conv (fun _ => 0) errorTail 1 <
      prob {_ω : Unit | horizontal (fun _ => 1+1) speed < delay (packet 1) (packet 5) 1} := by
  have hh : horizontal (fun _ => 1+1) speed < delay (packet 1) (packet 5) 1 := by
    rw [actual_delay]
    exact lt_of_le_of_lt horizontal_le_two (by norm_num)
  simp [convolution_zero,hh]

end LeanQueueingTheory.NetworkCalculus.DelayExample
