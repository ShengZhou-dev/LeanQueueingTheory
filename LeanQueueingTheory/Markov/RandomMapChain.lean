import LeanQueueingTheory.Markov.DrivenKernel

/-! # A countable-state Markov chain driven by iid random maps

One random map has one coordinate for every possible present state. Its
coordinate at state i has transition law K i. Only the coordinate of the
actual present state is used at each tick.
-/
namespace LeanQueueingTheory.Markov.RandomMapChain
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability.IidSequence
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
abbrev Maps (E : Type*) := ℕ → E → E
noncomputable abbrev rowMaps (K : Kernel E E) := Measure.infinitePi (fun i => K i)
noncomputable abbrev law (K : Kernel E E) := Measure.infinitePi (fun _ : ℕ => rowMaps K)

def state (n : ℕ) (i : E) (w : Maps E) := MarkedChain.after (fun j m => m j) n i w

@[fun_prop] theorem measurable_state (n : ℕ) (i : E) : Measurable (state n i) :=
  MarkedChain.measurable_after_of_countable_states (fun j (m : E → E) => m j) (fun j => measurable_pi_apply j) n i

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
theorem state_add (m n : ℕ) (i : E) (w : Maps E) :
    state (m+n) i w = state n (state m i w) (suffix m w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold state at ih ⊢
    rw [Nat.add_succ, MarkedChain.after_succ_last, MarkedChain.after_succ_last _ n,ih]
    rfl

variable (K : Kernel E E) [IsMarkovKernel K]

theorem state_law (n : ℕ) (i : E) : HasLaw (state n i) ((K^n) i) (law K) :=
  MarkedChain.kernel_law (fun j (m : E → E) => m j) (fun j => measurable_pi_apply j) (rowMaps K) K
    (fun j => (measurePreserving_eval_infinitePi (fun k => K k) j).hasLaw) n i

/-- The state after n ticks is independent of all later proposals. -/
theorem state_tail (n : ℕ) (i : E) :
    HasLaw (fun w => (state n i w,suffix n w)) (((K^n) i).prod (law K)) (law K) := by
  let extend := fun v : Fin n → E → E => fun j : ℕ => if h : j < n then v ⟨j,h⟩ else id
  have hm : Measurable extend := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j < n
    · simpa only [extend,dif_pos hj] using measurable_pi_apply (⟨j,hj⟩ : Fin n)
    · simp only [extend,dif_neg hj]
      exact measurable_const
  have he : (state n i ∘ extend) ∘ (fun w : Maps E => fun j : Fin n => w j) = state n i := by
    funext w
    exact MarkedChain.after_congr _ _ _ (fun j hj => by simp only [extend,dif_pos hj])
  have h := (prefix_indep_suffix (rowMaps K) n).comp ((measurable_state n i).comp hm) measurable_id
  rw [he] at h
  exact h.hasLaw_prod (state_law K n i) (suffix_law (rowMaps K) n)

end LeanQueueingTheory.Markov.RandomMapChain
