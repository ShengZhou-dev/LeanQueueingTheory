import LeanQueueingTheory.Queue.TaggedOverflow

/-! # FCFS occupancy from customer ages and ordered completion times

History index zero denotes the most recent arrival. Each mark contains the
customer's service time and the gap from the preceding arrival. A customer
is present until its completion, excluding the departure endpoint.
-/
namespace LeanQueueingTheory.Queue.GIGITail
open MeasureTheory ProbabilityTheory Filter Set Real
open LeanQueueingTheory.Probability.IidSequence
open scoped Topology ENNReal NNReal
noncomputable section

def elapsed (n : ℕ) (w : History) := ∑ i ∈ Finset.range n, gap (w i)
@[fun_prop] theorem measurable_elapsed (n : ℕ) : Measurable (elapsed n) := by unfold elapsed; fun_prop
theorem elapsed_nonneg (n : ℕ) (w : History) : 0 ≤ elapsed n w :=
  Finset.sum_nonneg (fun i _ => (w i).2.coe_nonneg)

/-- The tagged completion after prepending the next arrival obeys exactly
T' = V' + max(0,T-U'). The event formulation also covers infinite suprema. -/
theorem late_next (w : History) (x : ℝ) :
    w ∈ late x ↔ x < service (w 0) ∨ suffix 1 w ∈ late (x-net (w 0)) := by
  have eq (n : ℕ) : candidate (n+1) w = net (w 0)+candidate n (suffix 1 w) := by
    simp [candidate,Finset.sum_range_succ',suffix,Nat.add_comm,add_assoc,add_left_comm]
  constructor
  · rintro ⟨n,hn⟩
    cases n with
    | zero => exact Or.inl (by simpa [candidate] using hn)
    | succ n => exact Or.inr ⟨n,by rw [eq] at hn; linarith⟩
  · rintro (h | ⟨n,hn⟩)
    · exact ⟨0,by simpa [candidate] using h⟩
    · exact ⟨n+1,by rw [eq]; linarith⟩

def present (n : ℕ) (w : History) (a : ℝ) : Prop := suffix n w ∈ late (a+elapsed n w)
theorem measurable_present (n : ℕ) : MeasurableSet {z : History × ℝ | present n z.1 z.2} :=
  ((measurable_snd.add ((measurable_elapsed n).comp measurable_fst)).prodMk
    ((measurable_suffix n).comp measurable_fst)) measurable_late

theorem present_prefix (n : ℕ) {w : History} {a : ℝ} (h : present (n+1) w a) : present n w a := by
  apply (late_next (suffix n w) _).mpr
  right
  have eq : suffix 1 (suffix n w) = suffix (n+1) w := by funext i; simp [suffix,Nat.add_assoc]
  rw [eq]
  apply late_mono _ h
  simp only [elapsed,Finset.sum_range_succ,suffix,Nat.add_zero,net]
  linarith [(w n).1.coe_nonneg]

/-- Number of customers whose completion lies strictly after the observation
time. Its level sets are the successive customer-presence events. -/
def population (w : History) (a : ℝ) : ℝ≥0∞ := by
  classical exact ⨆ n : ℕ, if present n w a then ((n+1:ℕ):ℝ≥0∞) else 0

@[fun_prop] theorem measurable_population : Measurable (fun p : History × ℝ => population p.1 p.2) := by
  classical
  exact Measurable.iSup (fun n => Measurable.ite (measurable_present n) measurable_const measurable_const)

theorem population_gt (n : ℕ) (w : History) (a : ℝ) : (n:ℝ≥0∞) < population w a ↔ present n w a := by
  classical
  rw [population,lt_iSup_iff]
  constructor
  · rintro ⟨k,hk⟩
    split at hk <;> rename_i h
    · have hnk : n ≤ k := Nat.le_of_lt_succ (by exact_mod_cast hk)
      exact (antitone_nat_of_succ_le (f := fun j => present j w a) (fun j => present_prefix j) hnk) h
    · exact (not_lt_of_ge (bot_le : (0:ℝ≥0∞) ≤ n)) hk |>.elim
  · intro h
    exact ⟨n,by rw [if_pos h]; exact_mod_cast Nat.lt_succ_self n⟩

theorem population_ge (n : ℕ) (w : History) (a : ℝ) :
    ((n+1:ℕ):ℝ≥0∞) ≤ population w a ↔ present n w a := by
  classical
  constructor
  · exact fun h => (population_gt n w a).mp ((show (n:ℝ≥0∞)<((n+1:ℕ):ℝ≥0∞) by exact_mod_cast Nat.lt_succ_self n).trans_le h)
  · intro h
    apply le_trans _ (le_iSup (fun j : ℕ => if present j w a then ((j+1:ℕ):ℝ≥0∞) else 0) n)
    rw [if_pos h]

end
end LeanQueueingTheory.Queue.GIGITail
