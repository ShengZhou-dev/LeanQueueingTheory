import LeanQueueingTheory.Network.BCMPStation
import LeanQueueingTheory.Markov.PhasePoissonCount

/-! # Service-phase traffic from a transient phase-type representation -/
namespace LeanQueueingTheory.Network.BCMP
open Matrix Markov.PhaseType
open scoped NNReal ENNReal

/-- Visit time to a phase is mean time per admitted customer, in units of
service effort. It does not depend on scheduling at the station. -/
structure Phases (P : Type*) [Fintype P] where
  start : P → ℝ≥0∞
  move : P → P → ℝ≥0∞
  finish : P → ℝ≥0∞
  time : P → ℝ≥0∞
  start_sum : ∑ i,start i=1
  exit_sum : ∑ i,time i*finish i=1
  phase_sum : ∀ j,start j+∑ i,time i*move i j=time j*(finish j+∑ k,move j k)

namespace Phases
variable {P : Type*} [Fintype P] [DecidableEq P] (R : Representation P)

noncomputable def occupation := (fun i => (R.initial i:ℝ)) ᵥ* (-R.generator)⁻¹

private theorem nonneg (j : P) : 0≤occupation R j := by
  have nn (i : P) : 0≤(-R.generator)⁻¹ i j := by simpa [Representation.resolvent,shifted] using R.resolvent_nonneg 0 i j
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (R.initial i).coe_nonneg (nn i))

private theorem equation : occupation R ᵥ* (-R.generator) = fun i => (R.initial i:ℝ) := by
  rw [occupation,vecMul_vecMul,nonsing_inv_mul _ ((-R.generator).isUnit_iff_isUnit_det.mp R.nonsingular.neg),vecMul_one]

noncomputable def jump (i j : P) := if i=j then 0 else R.generator i j

private theorem jump_nn (i j : P) : 0≤jump R i j := by by_cases h : i=j <;> simp [jump,h,R.off_diag]

private theorem split_diag (i j : P) : jump R i j=R.generator i j-(if i=j then R.generator j j else 0) := by
  by_cases h : i=j <;> simp [jump,h]

private theorem service (j : P) : R.exitRate j+∑ k,jump R j k= -R.generator j j := by
  simp [Representation.exitRate,split_diag,Finset.sum_sub_distrib]; ring

theorem exit_flow : ∑ i,occupation R i*R.exitRate i=1 := by
  have eq : R.exitRate=(-R.generator)*ᵥ(fun _ => (1:ℝ)) := by ext i; simp [Representation.exitRate,mulVec,dotProduct]
  change occupation R ⬝ᵥ R.exitRate=_
  rw [eq,dotProduct_mulVec,equation,dotProduct]; simpa using congrArg (fun x : ℝ≥0 => (x:ℝ)) R.normalized

theorem conservation (j : P) :
    (R.initial j:ℝ)+∑ i,occupation R i*jump R i j=occupation R j*(R.exitRate j+∑ k,jump R j k) := by
  have e := congrFun (equation R) j
  simp only [vecMul,dotProduct,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib] at e
  rw [service R j]
  simp only [split_diag,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  linarith

noncomputable def ofRepresentation : Phases P where
  start i := R.initial i
  move i j := ENNReal.ofReal (jump R i j)
  finish i := ENNReal.ofReal (R.exitRate i)
  time i := ENNReal.ofReal (occupation R i)
  start_sum := by rw [←ENNReal.ofNNReal_finsetSum,R.normalized,ENNReal.coe_one]
  exit_sum := by
    simp only [←ENNReal.ofReal_mul (nonneg R _),←ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (nonneg R i) (R.exitRate_nonneg i)),
      exit_flow,ENNReal.ofReal_one]
  phase_sum j := by

    simpa only [ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_add (R.initial j).coe_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (nonneg R i) (jump_nn R i j))),
      ENNReal.ofReal_add (R.exitRate_nonneg j) (Finset.sum_nonneg (fun k _ => jump_nn R j k)),
      ENNReal.ofReal_mul (nonneg R _),ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (nonneg R i) (jump_nn R i j)),
      ENNReal.ofReal_sum_of_nonneg (fun k _ => jump_nn R j k)] using congrArg ENNReal.ofReal (conservation R j)

end Phases
end LeanQueueingTheory.Network.BCMP
