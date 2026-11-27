import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-! # The invariant post-mark distribution of an embedded countable chain

An unmarked clock tick uses S and a selected tick uses D. The next selected
tick occurs after zero or more silent ticks. Summing their disjoint path
weights gives the trace kernel. A stationary input feeds the trace with
post-mark flux, normalized by the probability of a selected tick.
-/
namespace LeanQueueingTheory.Markov.MarkedEpochs
open scoped ENNReal
variable {I : Type*}
abbrev Row (I : Type*) := I → ℝ≥0∞
abbrev Block (I : Type*) := I → Row I

noncomputable def act (p : Row I) (S : Block I) : Row I := fun j => ∑' i,p i*S i j

theorem add_act (p q : Row I) (S : Block I) : act (p+q) S=act p S+act q S := by
  funext j; simp only [act,Pi.add_apply,add_mul,ENNReal.tsum_add]
theorem act_add (p : Row I) (S D : Block I) : act p (S+D)=act p S+act p D := by
  funext j; simp only [act,Pi.add_apply,mul_add,ENNReal.tsum_add]
theorem act_le {p q : Row I} (h : p≤q) (S : Block I) : act p S≤act q S :=
  fun _ => ENNReal.tsum_le_tsum (fun k => mul_le_mul_left (h k) _)

noncomputable def paths (S D : Block I) : ℕ → Block I
  | 0 => D
  | n+1 => fun i => act (S i) (paths S D n)

noncomputable def nextMark (S D : Block I) : Block I := fun i j => ∑' n,paths S D n i j

theorem act_paths (p : Row I) (S D : Block I) (n : ℕ) :
    act p (paths S D (n+1))=act (act p S) (paths S D n) := by
  funext j; change (∑' i,p i*∑' k,S i k*paths S D n k j)=∑' k,(∑' i,p i*S i k)*paths S D n k j
  simp_rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_right,mul_assoc]
  exact ENNReal.tsum_comm

theorem flux_invariant (p : PMF I) (S D : Block I) (stationary : act p (S+D)=p)
    (sure : ∀ i,∑' j,nextMark S D i j=1) : act (act p D) (nextMark S D)=act p D := by
  let q:=act p D
  have ledger : act p S+q=p := (act_add p S D).symm.trans stationary
  have telescope (n : ℕ) (j : I) :
      (∑ k ∈ Finset.range n,act q (paths S D k) j)+act p (paths S D n) j=q j := by
    induction n with
    | zero => simp [paths,q]
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc,act_paths]
      have e:=congrFun (add_act (act p S) q (paths S D n)) j
      rw [ledger] at e
      rw [add_comm (act q _ j),←show act p (paths S D n) j=act (act p S) (paths S D n) j+act q (paths S D n) j from e]
      exact ih
  have dom (j : I) : act q (nextMark S D) j≤q j := by
    change (∑' i,q i*∑' n,paths S D n i j)≤q j
    simp_rw [←ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    apply ENNReal.tsum_le_of_sum_range_le
    intro n; exact (le_add_right le_rfl).trans_eq (telescope n j)
  have total : (∑' j,act q (nextMark S D) j)=∑' i,q i := by
    unfold act; rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left,sure,mul_one]
  have bound (j : I) : q j≤p j := by rw [←ledger]; exact le_add_left le_rfl
  have finite : (∑' i,q i)≠⊤ := ((ENNReal.tsum_le_tsum bound).trans_lt (p.tsum_coe ▸ ENNReal.one_lt_top)).ne
  funext j
  by_contra ne
  have lt:=(dom j).lt_of_ne ne
  classical
  let r:=act q (nextMark S D)
  have h₁:=ENNReal.tsum_eq_add_tsum_ite (f := r) j
  have h₂:=ENNReal.tsum_eq_add_tsum_ite (f := q) j
  have nf:=(ENNReal.add_ne_top.mp (h₁.symm.trans_ne (total.trans_ne finite))).2
  have off : (∑' i,if i=j then 0 else r i)≤∑' i,if i=j then 0 else q i :=
    ENNReal.tsum_le_tsum (fun i => by by_cases hi : i=j <;> simp [hi,r,dom])
  exact (ENNReal.add_lt_add_of_lt_of_le nf lt off).ne (h₁.symm.trans (total.trans h₂))

/-- Distribution of the destination conditional on observing the chosen
mark. Jointly sampling initial and terminal states weights the (i,j)
transition by its stationary flux p_i D_ij. -/
noncomputable def observed (p : PMF I) (D : Block I) (pos : (∑' j,act p D j)≠0)
    (finite : (∑' j,act p D j)≠⊤) : PMF I :=
  ⟨fun j => (∑' i,act p D i)⁻¹*act p D j,ENNReal.summable.hasSum_iff.mpr (by
    rw [ENNReal.tsum_mul_left,ENNReal.inv_mul_cancel pos finite])⟩

theorem observed_balance (p : PMF I) (S D : Block I) (stationary : act p (S+D)=p)
    (sure : ∀ i,∑' j,nextMark S D i j=1) (pos : (∑' i,act p D i)≠0) :
    ∃ f : (∑' i,act p D i)≠⊤,act (observed p D pos f) (nextMark S D)=observed p D pos f := by
  have le (i : I) : act p D i≤p i := by
    have e:=congrFun ((act_add p S D).symm.trans stationary) i
    exact (le_add_left le_rfl).trans_eq e
  have fin:=(ENNReal.tsum_le_tsum le).trans_lt (p.tsum_coe ▸ ENNReal.one_lt_top)
  refine ⟨fin.ne,?_⟩
  funext j
  change (∑' i,((∑' k,act p D k)⁻¹*act p D i)*nextMark S D i j)=_
  simp_rw [mul_assoc,ENNReal.tsum_mul_left]
  exact congrArg ((∑' k,act p D k)⁻¹*·) (congrFun (flux_invariant p S D stationary sure) j)

end LeanQueueingTheory.Markov.MarkedEpochs
