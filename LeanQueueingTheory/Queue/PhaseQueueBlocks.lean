import LeanQueueingTheory.Queue.PhaseClockRates
import LeanQueueingTheory.Markov.BlockClockLaw
import LeanQueueingTheory.Markov.BlockClockDrift

/-! # PH/PH/1 and its exponential specializations, §7.5

The empty state records only the current arrival phase. On entering a
busy period a new service phase is sampled. When the last customer
leaves, only the arrival phase survives. -/
namespace LeanQueueingTheory.Queue.PhaseQueue
open Markov Markov.PhaseType Markov.QuasiBirthDeath PhaseClock
open scoped NNReal ENNReal
variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  (A : Representation I) (S : Representation H)

noncomputable def blocks : BlockClock I (I × H) where
  speed := speed A+speed S
  positive := add_pos (BatchMarkov.speed_pos _) (BatchMarkov.speed_pos _)
  low i j := silent A i j+(if i=j then speed S else 0)
  enter i k := reset A i k.1*S.initial k.2
  leave x j := if x.1=j then exit S x.2 else 0
  up x y := if x.2=y.2 then reset A x.1 y.1 else 0
  stay x y := (if x.2=y.2 then silent A x.1 y.1 else 0)+(if x.1=y.1 then silent S x.2 y.2 else 0)
  down x y := if x.1=y.1 then reset S x.2 y.2 else 0
  low_sum i := by
    simp only [Finset.sum_add_distrib,Fintype.sum_prod_type,←Finset.mul_sum,S.normalized,mul_one,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,reset_sum]
    rw [add_right_comm,total]
  tail_sum x := by
    simp only [Fintype.sum_prod_type,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    have eq (f : H → ℝ≥0) : (∑ i : I,∑ j : H,if x.1=i then f j else 0)=∑ j,f j := by
      rw [Finset.sum_comm]; simp
    rw [eq,eq,reset_sum,reset_sum]
    calc
      _=((∑ j,silent A x.1 j)+exit A x.1)+((∑ k,silent S x.2 k)+exit S x.2) := by ac_rfl
      _=_ := by rw [total,total]
  leave_sum x := by
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Fintype.sum_prod_type]
    rw [Finset.sum_comm]; simp [reset_sum]

/-- A single transient phase of rate r has exponential survival. -/
noncomputable def exponential (r : ℝ≥0) (hr : 0<r) : Representation Unit where
  initial _ := 1
  normalized := by simp
  generator := (-((r:ℝ))) • (1 : Matrix Unit Unit ℝ)
  off_diag i j h := (h (Subsingleton.elim _ _)).elim
  row_sum i := by simp [Subsingleton.elim i ()]
  nonsingular := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_unique]
    simpa using (isUnit_iff_ne_zero.mpr (NNReal.coe_pos.mpr hr).ne')

end LeanQueueingTheory.Queue.PhaseQueue
