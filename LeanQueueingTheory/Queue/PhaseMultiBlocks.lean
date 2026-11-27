import LeanQueueingTheory.Queue.PhaseQueueBlocks
import LeanQueueingTheory.Markov.BlockClockCap

/-! # PH/M/s with one phase clock per arrival stream

Levels below the number of servers retain their actual number of busy
servers. At and above the first saturated level the departure intensity
is constant. A finite waiting room clips arrivals after updating their
PH phase. -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Markov Markov.PhaseType Markov.QuasiBirthDeath PhaseClock
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (A : Representation I)
abbrev Low (b : ℕ) (I : Type*) := Fin (b+1) × I
abbrev LowMark (I : Type*) := (I ⊕ I) ⊕ Bool

noncomputable def service (b : ℕ) (r : ℝ≥0) := (b+1 : ℕ)*r
noncomputable def boundaryWeight (b : ℕ) (r : ℝ≥0) (x : Low b I) : LowMark I → ℝ≥0
  | .inl (.inl j) => silent A x.2 j
  | .inl (.inr j) => reset A x.2 j
  | .inr false => (x.1.val:ℝ≥0)*r
  | .inr true => ((b+1-x.1.val:ℕ):ℝ≥0)*r

def boundaryMove (b : ℕ) (x : Low b I) : LowMark I → Low b I ⊕ I
  | .inl (.inl j) => .inl (x.1,j)
  | .inl (.inr j) => if h : x.1.val<b then .inl (⟨x.1.val+1,by omega⟩,j) else .inr j
  | .inr false => .inl (⟨x.1.val-1,by have := x.1.isLt; omega⟩,x.2)
  | .inr true => .inl x

noncomputable def toBoundary (b : ℕ) (r : ℝ≥0) (x : Low b I) (y : Low b I ⊕ I) :=
  ∑ l,if boundaryMove b x l=y then boundaryWeight A b r x l else 0

theorem boundary_total (b : ℕ) (r : ℝ≥0) (x : Low b I) :
    ∑ y,toBoundary A b r x y=speed A+service b r := by
  unfold toBoundary
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool]
  change ((∑ j,silent A x.2 j)+(∑ j,reset A x.2 j))+
    (((b+1-x.1.val:ℕ):ℝ≥0)*r+(x.1.val:ℝ≥0)*r)=_
  rw [reset_sum,total,←add_mul,←Nat.cast_add,Nat.sub_add_cancel x.1.isLt.le]
  rfl

noncomputable def blocks (b : ℕ) (r : ℝ≥0) : BlockClock (Low b I) I where
  speed := speed A+service b r
  positive := add_pos_of_pos_of_nonneg (BatchMarkov.speed_pos _) zero_le
  low x y := toBoundary A b r x (.inl y)
  enter x j := toBoundary A b r x (.inr j)
  leave i y := if (Fin.last b,i)=y then service b r else 0
  up := reset A
  stay := silent A
  down i j := if i=j then service b r else 0
  low_sum x := (Fintype.sum_sum_type _).symm.trans (boundary_total A b r x)
  tail_sum i := by rw [reset_sum,add_comm (exit A i),total]; simp
  leave_sum i := by simp

end LeanQueueingTheory.Queue.PhaseMulti
