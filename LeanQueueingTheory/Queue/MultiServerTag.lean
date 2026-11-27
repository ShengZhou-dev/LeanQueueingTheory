import LeanQueueingTheory.Queue.MultiServerPalm

/-! # FCFS position along the actual M/M/s population trajectory

The tagged position decreases only when the population makes a downward
jump. While the customer waits, every potential completion is an actual
downward jump and later arrivals queue behind it.
-/
namespace LeanQueueingTheory.Queue.MultiServer
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Markov LeanQueueingTheory.ContinuousTime LeanQueueingTheory.Probability
open scoped NNReal

variable (a : ℝ≥0) (s : ℕ) (hs : 0 < s)

noncomputable def taggedStep (z : ℕ × ℕ) (u : unitInterval) : ℕ × ℕ :=
  let n := (proposalClock a s hs none).propose z.1 u
  (n, if n < z.1 then z.2-1 else z.2)

theorem tagged_population (n k : ℕ) (w : Uniforms) :
    (MarkedChain.after (taggedStep a s hs) k (n+1,n+1-s) w).1 =
      MarkedChain.after (proposalClock a s hs none).propose k (n+1) w := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [MarkedChain.after_succ_last,taggedStep,ih]

theorem tagged_position (n k : ℕ) (w : Uniforms) :
    let z := MarkedChain.after (taggedStep a s hs) k (n+1,n+1-s) w
    let flags := fun j => arrivalFlag (arrivalCut a s hs) (w j)
    z.2 ≤ z.1-s ∧ z.2 = (n+1-s) - (k-BernoulliBlocks.tally k flags) := by
  let flags := fun j => arrivalFlag (arrivalCut a s hs) (w j)
  induction k with
  | zero => simp [MarkedChain.after,BernoulliBlocks.tally]
  | succ k ih =>
    let z := MarkedChain.after (taggedStep a s hs) k (n+1,n+1-s) w
    change z.2 ≤ z.1-s ∧ z.2 = (n+1-s)-(k-BernoulliBlocks.tally k flags) at ih
    rw [MarkedChain.after_succ_last]
    let v := (proposalClock a s hs none).propose z.1 (w k)
    let rest := if v < z.1 then z.2-1 else z.2
    change rest ≤ v-s ∧ rest = (n+1-s)-(k+1-BernoulliBlocks.tally (k+1) flags)
    have count := BernoulliBlocks.tally_le k flags
    have tally : BernoulliBlocks.tally (k+1) flags =
        BernoulliBlocks.tally k flags + (if flags k then 1 else 0) := Finset.sum_range_succ ..
    rw [tally]
    by_cases hbusy : s ≤ z.1
    · have hm := saturated_step a s hs hbusy (w k)
      change v = (if flags k then z.1+1 else z.1-1) at hm
      cases hb : flags k
      · simp only [hb,Bool.false_eq_true,if_false] at hm
        simp only [rest,hm,if_pos (show z.1-1 < z.1 by omega),Bool.false_eq_true,if_false,add_zero]
        omega
      · simp only [hb,if_true] at hm
        simp only [rest,hm,if_neg (show ¬z.1+1 < z.1 by omega),if_true]
        omega
    · have hz : z.2 = 0 := by omega
      have hrest : rest = 0 := by simp [rest,hz]
      rw [hrest]
      cases flags k <;> simp <;> omega

theorem still_waiting_iff (n k : ℕ) (w : Uniforms) :
    0 < (MarkedChain.after (taggedStep a s hs) k (n+1,n+1-s) w).2 ↔
      s + (k-BernoulliBlocks.tally k (fun j => arrivalFlag (arrivalCut a s hs) (w j))) ≤ n := by
  rw [(tagged_position a s hs n k w).2]
  omega

/-- On the same clock realization, the measured waiting time exceeds t
exactly when the tag has yet to enter service after all proposals before t. -/
theorem wait_iff_position {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : CountPath Ω) (hN : IsPoissonProcess N (a+s) P) (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ z ∂P.prod uniformLaw, ((t:ℝ) < wait a s hs N (n,z)) ↔
      0 < (MarkedChain.after (taggedStep a s hs) (N t z.1) (n+1,n+1-s) z.2).2 := by
  have hS := service_process a s hs N hN
  filter_upwards [Epochs.readTime_gt_iff (by exact_mod_cast hs) hS t] with z hz
  rw [still_waiting_iff]
  change (t:ℝ) < FCFS.completion s n _ ↔ s + serviceCount a s hs N t z ≤ n
  unfold FCFS.completion
  split_ifs with hn
  · rw [hz]; omega
  · exact iff_of_false (not_lt_of_ge t.coe_nonneg) (by omega)

end LeanQueueingTheory.Queue.MultiServer
