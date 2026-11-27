import LeanQueueingTheory.Queue.ReservedExample
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # No-preemption diagonal roots and the column-index recurrence -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Green
open Matrix
open scoped ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {O : Type*} [LinearOrder O]
theorem triangular_rate (B S D : Mat I I) (b : I → O)
    (hB : B.BlockTriangular b) (hS : S.BlockTriangular b) (hD : D.BlockTriangular b) :
    (rate B S D).BlockTriangular b := by
  have walk (n k : ℕ) : (visits B S D (1 : Mat I I) n k).BlockTriangular b := by
    induction n generalizing k with
    | zero => cases k with | zero => exact blockTriangular_one | succ _ => exact blockTriangular_zero
    | succ n ih =>
      cases k with
      | zero => exact ((ih 0).mul hS).add ((ih 1).mul hD)
      | succ k => exact (((ih k).mul hB).add ((ih (k+1)).mul hS)).add ((ih (k+2)).mul hD)
  apply hB.mul
  intro i j lt
  change (∑' n,visits B S D (1 : Mat I I) n 0 i j)=0
  simp only [walk _ _ lt,tsum_zero]

end LeanQueueingTheory.Markov.QuasiBirthDeath.Green

namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Matrix
variable {s : ℕ} (P : Pool s)
noncomputable def reservedDeath (j : Fin (s+1)) : ℝ:=((s-j.val:ℕ):ℝ)*P.delayService
noncomputable def noPriorityA : Matrix (Fin (s+1)) (Fin (s+1)) ℝ := fun k j =>
  (if k=j then -((P.delayArrival:ℝ)+P.reservedDeath j+j.val*P.lossService) else 0)+
    (if j.val<s ∧ k=up j then ((j.val:ℝ)+1)*P.lossService else 0)

/-- Expansion of the generator quadratic in column j. The service count
and diagonal loss count come from j. The only incoming loss completion
is from phase j+1. -/
theorem column_recursion (R : Matrix (Fin (s+1)) (Fin (s+1)) ℝ)
    (eq : R^2*diagonal P.reservedDeath+R*P.noPriorityA+diagonal (fun _ => (P.delayArrival:ℝ))=0)
    (i j : Fin (s+1)) :
    (∑ k,R i k*R k j)*P.reservedDeath j-
      R i j*((P.delayArrival:ℝ)+P.reservedDeath j+j.val*P.lossService)+
      (if j.val<s then R i (up j)*(((j.val:ℝ)+1)*P.lossService) else 0)+
      (if i=j then (P.delayArrival:ℝ) else 0)=0 := by
  have h:=congrArg (fun M : Matrix (Fin (s+1)) (Fin (s+1)) ℝ => M i j) eq
  by_cases hj : j.val<s <;>
    simpa [hj,mul_diagonal,pow_two,Matrix.mul_apply,noPriorityA,mul_add,Finset.sum_add_distrib,
      mul_ite,Matrix.diagonal_apply,sub_eq_add_neg,add_assoc] using h

/-- All eigenvalues of a lower triangular real rate matrix are read
from the diagonal. No ordering of the diagonal entries is assumed. -/
theorem diagonal_spectrum (R : Matrix (Fin (s+1)) (Fin (s+1)) ℝ)
    (lower : ∀ i j,i<j → R i j=0) (z : ℝ) :
    R.charpoly.eval z=0 ↔ ∃ i,R i i=z := by
  have upper : R.transpose.IsUpperTriangular := fun _ _ h => lower _ _ h
  rw [←Matrix.charpoly_transpose,Matrix.charpoly_of_isUpperTriangular _ upper]
  simp [Polynomial.eval_prod,Finset.prod_eq_zero_iff]
  exact exists_congr fun _ => sub_eq_zero.trans eq_comm

/-- The root below one in (7.6.24), including a zero offered rate. -/
theorem diagonal_rate_root {a u c r : ℝ} (hu : 0<u) (hc : 0≤c) (hr : 0≤r) (lt : r<1)
    (eq : u*r^2-(a+u+c)*r+a=0) :
    r=((a+u+c)-Real.sqrt ((a+u+c)^2-4*u*a))/(2*u) := by
  have le : u*r≤a := by
    by_contra! h
    nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr lt) (sub_neg.mpr h),eq,mul_nonneg hc hr]
  have pos : 0≤a+u+c-2*u*r := by nlinarith only [mul_pos hu (sub_pos.mpr lt),hc,le]
  have disc : (a+u+c)^2-4*u*a=(a+u+c-2*u*r)^2 := by
    linear_combination -4*u*eq
  rw [disc,Real.sqrt_sq pos]
  field_simp
  ring

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool
