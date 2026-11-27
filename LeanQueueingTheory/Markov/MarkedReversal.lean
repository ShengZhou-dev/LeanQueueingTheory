import LeanQueueingTheory.Markov.MarkedRows

/-! # Reversal of a stationary labeled proposal chain

A state of zero stationary mass is allowed. For reverse transitions out of
such a state one may reuse the reverse row at any state of positive mass.
-/
namespace LeanQueueingTheory.Markov.MarkedRows
open MeasureTheory ProbabilityTheory Network.NodeTransfer
open scoped ENNReal

variable {L E : Type*}

noncomputable def part (f : L → Bool) (a : Bool) (g : L → ℝ≥0∞) :=
  ∑' l,if f l=a then g l else 0

theorem parts (f : L → Bool) (g : L → ℝ≥0∞) : part f false g+part f true g=∑' l,g l := by
  rw [part,part,← ENNReal.tsum_add]; apply tsum_congr; intro l; cases f l <;> simp

theorem grouped (K : L → Rates E) (f : L → Bool) (x : E) (a : Bool) :
    (∑' z : L × E,if f z.1=a then K z.1 x z.2 else 0)=part f a (fun l => total (K l) x) := by
  rw [ENNReal.tsum_prod']; apply tsum_congr; intro l; by_cases h : f l=a <;> simp [h,total]

theorem flags_add (p : unitInterval) : Flags p {false}+Flags p {true}=1 := by
  rw [← measure_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton _),
    show ({false}:Set Bool)∪{true}=Set.univ by ext b; cases b <;> simp,measure_univ]

theorem flags_true (p : unitInterval) : Flags p {true}=(unitInterval.toNNReal p:ℝ≥0∞) :=
  bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by decide)

theorem by_parts (f : L → Bool) (g : L → ℝ≥0∞) (p : unitInterval) (mass : ℝ≥0∞) (finite : mass ≠ ∞)
    (sum : ∑' l,g l=mass) (hit : part f true g=Flags p {true}*mass) (a : Bool) :
    part f a g=Flags p {a}*mass := by
  cases a with
  | true => exact hit
  | false =>
    apply (ENNReal.add_left_inj (a := Flags p {true}*mass) (ENNReal.mul_ne_top (measure_ne_top _ _) finite)).mp
    rw [← hit,parts,sum,hit,← add_mul,flags_add,one_mul]

noncomputable def ofRows (K : L → Rates E) (f d : L → Bool) (p : unitInterval)
    (rows : ∀ x,∑' l,total (K l) x=1)
    (input : ∀ x,part f true (fun l => total (K l) x)=Flags p {true}) : Model E L where
  prob := K
  input := f
  output := d
  p := p
  row x a := by
    rw [grouped,← mul_one (Flags p {a})]
    exact by_parts f _ p 1 ENNReal.one_ne_top (rows x) (by simpa using input x) a

namespace Model
variable (D : Model E L) (w : E → ℝ≥0∞) (q : unitInterval)

structure Balance : Prop where
  station : ∀ y,∑' l,push w (D.prob l) y=w y
  output : ∀ y,part D.output true (fun l => push w (D.prob l) y)=Flags q {true}*w y

variable {D w q} (B : Balance D w q) (finite : ∀ x,w x ≠ ∞) (base : E) (pos : w base ≠ 0)

private noncomputable def anchor (w : E → ℝ≥0∞) (base y : E) := if w y=0 then base else y

include pos in
private theorem anchor_pos (y : E) : w (anchor w base y) ≠ 0 := by
  by_cases h : w y=0 <;> simp [anchor,h,pos]

noncomputable def backward (l : L) (y x : E) :=
  w x * D.prob l x (anchor w base y) * (w (anchor w base y))⁻¹

include B finite pos
omit pos in
theorem edge_reverse (l : L) (x y : E) : w y*backward (D := D) (w := w) base l y x=w x*D.prob l x y := by
  by_cases h : w y=0
  · rw [h,zero_mul]
    have hz : ∑' k,push w (D.prob k) y=0 := (B.station y).trans h
    exact (ENNReal.tsum_eq_zero.mp (ENNReal.tsum_eq_zero.mp hz l) x).symm
  · simp only [backward,anchor,if_neg h]
    rw [mul_comm, mul_assoc,ENNReal.inv_mul_cancel h (finite y),mul_one]

theorem backward_part (a : Bool) (y : E) :
    part D.output a (fun l => total (backward (D := D) (w := w) base l) y)=Flags q {a} := by
  let z := anchor w base y
  have hp := by_parts D.output (fun l => push w (D.prob l) z) q (w z) (finite z) (B.station z) (B.output z) a
  have hh (l) : total (backward (D := D) (w := w) base l) y=push w (D.prob l) z*(w z)⁻¹ := ENNReal.tsum_mul_right
  simp only [hh,part,← ite_zero_mul,ENNReal.tsum_mul_right]
  change part D.output a (fun l => push w (D.prob l) z)*(w z)⁻¹=_
  rw [hp,mul_assoc,ENNReal.mul_inv_cancel (anchor_pos base pos y) (finite z),mul_one]

noncomputable def reverse : Model E L where
  prob := backward (D := D) (w := w) base
  input := D.output
  output := D.input
  p := q
  row y a := (grouped _ _ y a).trans (backward_part B finite base pos a y)

omit B finite pos in
private theorem original_row (x : E) : ∑' l,total (D.prob l) x=1 := by
  rw [← parts D.input,← grouped,← grouped,D.row,D.row,flags_add]

theorem reverse_balance : (reverse B finite base pos).Balance w D.p := by
  have col (l : L) (x : E) :
      push w ((reverse B finite base pos).prob l) x=w x*total (D.prob l) x := by
    unfold push; simp only [reverse,edge_reverse B finite base,ENNReal.tsum_mul_left,total]
  constructor
  · intro y; simp only [col,ENNReal.tsum_mul_left,original_row,mul_one]
  · intro y
    change part D.input true (fun l => push w ((reverse B finite base pos).prob l) y)=_
    simp only [col,part,← mul_ite_zero,ENNReal.tsum_mul_left]
    change w y*part D.input true (fun l => total (D.prob l) y)=_
    rw [← grouped,D.row,mul_comm]

/-- Forward and reverse masses of a finite labeled cylinder. -/
theorem path_reverse (n : ℕ) (state : ℕ → E) (label : ℕ → L) :
    w (state 0)*(∏ j ∈ Finset.range n,D.prob (label j) (state j) (state (j+1)))=
    w (state n)*(∏ j ∈ Finset.range n,(reverse B finite base pos).prob (label j) (state (j+1)) (state j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,← mul_assoc,ih]
    change w (state n)*_ * D.prob (label n) (state n) (state (n+1))=w (state (n+1))*(_ *backward base (label n) (state (n+1)) (state n))
    rw [mul_right_comm (w (state n)),← edge_reverse B finite base]
    ac_rfl

end Model
end LeanQueueingTheory.Markov.MarkedRows
