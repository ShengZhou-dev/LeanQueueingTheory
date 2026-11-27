import LeanQueueingTheory.Queue.PhaseMultiRate

/-! # At a single server equation (7.5.37) must be imposed on the probability row

For Erlang-two arrivals with both stages of rate two and service rate
two, the first arrival phase cannot complete a renewal. The first row
of R vanishes. The C₀ specified in (7.5.35) is invertible and cannot
annihilate the full matrix in (7.5.37). -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Matrix Markov Markov.PhaseType PhaseClock
open scoped NNReal
noncomputable def erlangTwo : Representation (Fin 2) where
  initial i := if i=0 then 1 else 0
  normalized := by simp
  generator := !![-2,2;0,-2]
  off_diag i j ne := by fin_cases i <;> fin_cases j <;> norm_num at *
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_two]
  nonsingular := by rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two]; norm_num

private theorem erlang_inverse : (-erlangTwo.generator)⁻¹= (!![1/2,1/2;0,1/2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ:=!![1/2,1/2;0,1/2]
  have mul : (-erlangTwo.generator)*M=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M,erlangTwo,Matrix.mul_apply,Fin.sum_univ_two]
  have h:=congrArg ((-erlangTwo.generator)⁻¹ * ·) mul
  rw [←mul_assoc,nonsing_inv_mul _ ((-erlangTwo.generator).isUnit_iff_isUnit_det.mp erlangTwo.nonsingular.neg),
    one_mul,mul_one] at h
  exact h.symm

theorem single_boundary_counterexample :
    let T:=erlangTwo
    let R:=(blocks T 0 2).rateMatrix
    let C:=(2:ℝ) • (-T.generator)⁻¹
    frequency T<2 ∧ C*((-T.generator)-(2:ℝ) • R)≠0 := by
  dsimp only
  constructor
  · unfold frequency BatchMarkov.meanGap BatchMarkov.potential
    rw [erlang_inverse]; norm_num [erlangTwo,mulVec,dotProduct,Fin.sum_univ_two]
  · obtain ⟨v,_,rank⟩:=rank_one erlangTwo 0 2
    intro eq
    have e:=congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0-M 1 0) eq
    rw [rank,erlang_inverse] at e
    norm_num [erlangTwo,Representation.exitRate,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMulVec_apply] at e

end LeanQueueingTheory.Queue.PhaseMulti
