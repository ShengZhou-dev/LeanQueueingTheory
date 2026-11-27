import LeanQueueingTheory.Queue.MovableBoundary
import LeanQueueingTheory.Markov.LevelQuadratic

/-! # The no-preemption specialization of (7.6.24–25)

At one server a sufficiently slow immediate customer holds the only
channel while delay customers accumulate. The second diagonal entry
can dominate the first even in a stable system. -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Matrix Markov.QuasiBirthDeath.Green
abbrev PairMatrix := Matrix (Fin 2) (Fin 2) ℝ
noncomputable def exampleA : PairMatrix := !![-3,0;1/4,-5/4]
noncomputable def exampleD : PairMatrix := !![2,0;0,0]
noncomputable def exampleR : PairMatrix := !![1/2,0;1/2,4/5]

theorem rate_example : exampleR^2*exampleD+exampleR*exampleA+1=0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleR,exampleA,exampleD,pow_two,Matrix.mul_apply,Fin.sum_univ_two]

/-- The displayed solution is forced among all nonnegative matrices. -/
theorem rate_example_unique (X : PairMatrix) (nn : Positive X) (eq : X^2*exampleD+X*exampleA+1=0) : X=exampleR := by
  have entry (i j : Fin 2):=(congrArg (fun M : PairMatrix => M i j) eq)
  have e01:=entry 0 1
  have e11:=entry 1 1
  have e00:=entry 0 0
  have e10:=entry 1 0
  norm_num [pow_two,Matrix.mul_apply,Fin.sum_univ_two,exampleD,exampleA] at e00 e01 e10 e11
  have top : X 0 1=0 := by linarith
  have bot : X 1 1=4/5 := by linarith
  rw [bot] at e10
  rw [top] at e00
  have roots : (X 0 0-1/2)*(X 0 0-1)=0 := by nlinarith
  have d : X 0 0=1/2 := by
    rcases mul_eq_zero.mp roots with h|h
    · linarith
    · have z : X 0 0=1 := by linarith
      rw [z] at e10; linarith [nn 1 0]
  rw [d] at e10
  have off : X 1 0=1/2 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;> first | exact d | exact top | exact off | exact bot

theorem printed_priority_root :
    exampleR 0 0<exampleR 1 1 ∧ exampleR *ᵥ ![0,1]=(4/5:ℝ) • ![0,1] ∧
    -(1+1/4:ℝ)*exampleR 1 0+(1/4:ℝ)*exampleR 1 1≠0 := by
  refine ⟨by norm_num [exampleR],?_,by norm_num [exampleR]⟩
  ext i; fin_cases i <;> norm_num [exampleR,mulVec,dotProduct,Fin.sum_univ_two]

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool
