import LeanQueueingTheory.Markov.StationaryProposals
import LeanQueueingTheory.Markov.RandomMapChain

/-! # Finite mean return time to every atom of a stationary countable-state chain

On a finite observation window there can be only one last visit to the atom.
Summing the disjoint last-visit events bounds the mean return time, without
an initial moment or irreducibility assumption.
-/
namespace LeanQueueingTheory.Markov.RandomMapChain
open ProbabilityTheory MeasureTheory Set Filter
open LeanQueueingTheory.Probability.IidSequence
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

def avoid (o : E) (n : ℕ) : Set (Maps E) := {w | ∀ k : Fin n,state (k.val+1) o w≠o}

theorem measurable_avoid (o : E) (n : ℕ) : MeasurableSet (avoid o n) := by
  unfold avoid; rw [ofPred_forall]; exact MeasurableSet.iInter (fun k : Fin n => ((measurable_state (k.val+1) o) (measurableSet_singleton o).compl))

/-- `∞` on a path which never visits its initial state again. -/
noncomputable def returnTime (o : E) (w : Maps E) : ℝ≥0∞ :=
  ∑' n : ℕ,(avoid o n).indicator (fun _ => (1:ℝ≥0∞)) w

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
theorem return_at (o : E) (w : Maps E) (n : ℕ) (first : w ∈ avoid o n) (hit : state (n+1) o w=o) :
    returnTime o w=n+1 := by
  classical
  have t (m : ℕ) : w∈avoid o m ↔ m<n+1 := by
    constructor
    · intro h; by_contra! hn; exact h ⟨n,by omega⟩ hit
    · intro h k; exact first ⟨k.val,by omega⟩
  simp only [returnTime,indicator_apply,t]
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun m hm => if_neg (by simpa using hm))]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞)) (fun i hi => if_pos (Finset.mem_range.mp hi))]; simp

variable (K : Kernel E E) [IsMarkovKernel K]

theorem return_bound (π : Measure E) [IsProbabilityMeasure π] (inv : K.Invariant π) (o : E) :
    π {o}*(∫⁻ w,returnTime o w ∂law K) ≤ 1 := by
  classical
  let : Nonempty (E → E) := ⟨id⟩
  let Q := π.prod (law K)
  let F (r : ℕ) (z : E × Maps E) := (state r z.1 z.2,suffix r z.2)
  have hf (r : ℕ) : Measurable (F r) := (measurable_from_prod_countable_right (measurable_state r)).prodMk
    ((measurable_suffix r).comp measurable_snd)
  have stationary (r : ℕ) : HasLaw (F r) Q Q :=
    MarkedChain.stationary_tail (fun i (m : E → E) => m i) (fun i => measurable_pi_apply i) (rowMaps K) K
      (fun i => (measurePreserving_eval_infinitePi (fun j => K j) i).hasLaw) π inv r
  rw [show (∫⁻ w,returnTime o w ∂law K)=∑' n,law K (avoid o n) by
    unfold returnTime; rw [lintegral_tsum (fun n => (measurable_const.indicator (measurable_avoid o n)).aemeasurable)]
    simp only [lintegral_indicator (measurable_avoid o _),setLIntegral_const,one_mul],←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  let A (r : ℕ) := F r ⁻¹' ({o} ×ˢ avoid o (n-1-r))
  have mass (r : ℕ) : Q (A r)=π {o}*law K (avoid o (n-1-r)) := by
    exact ((stationary r).measure_eq (p := fun z => z ∈ ({o}:Set E) ×ˢ avoid o (n-1-r))
      ((measurableSet_singleton o).prod (measurable_avoid ..))).trans (Measure.prod_prod ..)
  have disj {r m : ℕ} (hr : r<m) (hm : m<n) : Disjoint (A r) (A m) := by
    apply Set.disjoint_left.mpr; intro z hz hw
    obtain ⟨hro,hn⟩ := hz; have hmo := hw.1
    change state r z.1 z.2=o at hro; change state m z.1 z.2=o at hmo
    have no := hn (⟨m-r-1,by omega⟩ : Fin (n-1-r))
    change state (m-r-1+1) o (suffix r z.2)≠o at no
    rw [←hro,←state_add,show r+(m-r-1+1)=m by omega] at no; exact no (hmo.trans hro.symm)
  have pair : (Finset.range n:Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj ne; rcases ne.lt_or_gt with h|h
    · exact disj h (Finset.mem_range.mp hj)
    · exact (disj h (Finset.mem_range.mp hi)).symm
  rw [←Finset.sum_range_reflect (fun m => π {o}*law K (avoid o m)) n]
  simp_rw [←mass]
  rw [←measure_biUnion_finset pair (fun r _ => hf r ((measurableSet_singleton o).prod (measurable_avoid ..)))]
  exact prob_le_one

theorem finite_mean_return (π : Measure E) [IsProbabilityMeasure π] (inv : K.Invariant π) (o : E) (pos : 0<π {o}) :
    (∫⁻ w,returnTime o w ∂law K)<⊤ := by
  by_contra! h; have b := return_bound K π inv o
  rw [top_le_iff.mp h,ENNReal.mul_top pos.ne'] at b; exact (ENNReal.one_lt_top).not_ge b

end LeanQueueingTheory.Markov.RandomMapChain
