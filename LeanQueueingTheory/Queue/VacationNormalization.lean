import LeanQueueingTheory.Queue.VacationOccupation

/-! # The phase row of time occupation after calendar normalization -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open Markov BatchAdmission Matrix Stage
set_option backward.isDefEq.respectTransparency false
variable {K : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (A : Input I K) (p : BatchAdmission.Policy) (v : VacationFlow.Policy) (D : Periods)

def duration (D : Periods) : Stage → PeriodLaw
  | vacation => D.vacation
  | setup => D.setup
  | busy => D.service
  | closing | standby => D.closing

theorem ordinary_end (w : State K I → ℝ) (inv : w ᵥ* embedded A p v D=w) (m : Stage)
    (hm : m=vacation ∨ m=setup ∨ m=busy) (n : Level K) (b : I) :
    ending A p D w m n b = (starts w m ᵥ* (A.arrivalChain p).terminal (duration D m)) (n,b) := by
  simp only [ending,vecMul,dotProduct,Fintype.sum_prod_type,starts]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro a _
  rcases hm with rfl|rfl|rfl
  · by_cases h : l=0
    · subst l; rfl
    · rw [valid_entry A p v D w inv ((vacation,l),a) h,zero_mul,zero_mul]
  all_goals rfl

private theorem combined_end (w : State K I → ℝ) (m : Stage) (H : Level K → Matrix I I ℝ)
    (he : ∀ l a n b, endpoint A p D ((m,l),a) (n,b) = H n a b) :
    projectedEnds A p D w m = project (starts w m) ᵥ* (∑ n, H n) := by
  ext b
  simp only [projectedEnds,ending,he,project,starts,Matrix.vecMul,dotProduct,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  simp_rw [Finset.sum_comm (f := fun l a => w ((m,l),a) * H _ a b)]
  exact Finset.sum_comm

theorem mode_drift (proper : IsUnit (A.jump p 0 0)) (w : State K I → ℝ)
    (inv : w ᵥ* embedded A p v D=w) (m : Stage) :
    cycleOccup A p D w m ᵥ* phaseGenerator A =
      projectedEnds A p D w m - project (starts w m) := by
  cases m with
  | closing =>
    rw [cycleOccup,vecMul_vecMul,stopped_drift,vecMul_sub,vecMul_one,
      combined_end A p D w closing (A.closeTerminal p D.closing) (fun _ _ _ _ => rfl)]
  | standby =>
    rw [cycleOccup,vecMul_vecMul,standby_drift A p proper,vecMul_sub,vecMul_one,
      combined_end A p D w standby (A.idleFirst p) (fun _ _ _ _ => rfl)]
  | vacation | setup | busy =>
    rw [cycleOccup,ordinary_drift]
    congr 1
    ext b; apply Finset.sum_congr rfl; intro n _
    exact (ordinary_end A p v D w inv _ (by simp) n b).symm

noncomputable def timePhase (w : State K I → ℝ) : I → ℝ := ∑ m, cycleOccup A p D w m

theorem timePhase_balance (proper : IsUnit (A.jump p 0 0)) (w : State K I → ℝ)
    (inv : w ᵥ* embedded A p v D=w) : timePhase A p D w ᵥ* phaseGenerator A = 0 := by
  rw [timePhase,sum_vecMul]
  simp_rw [mode_drift A p v D proper w inv]
  rw [Finset.sum_sub_distrib,phase_conservation A p v D w inv,sub_self]

theorem normalize (proper : IsUnit (A.jump p 0 0)) (w : State K I → ℝ)
    (inv : w ᵥ* embedded A p v D=w) (h : (∑ i,timePhase A p D w i) ≠ 0) :
    let π := (∑ i, timePhase A p D w i)⁻¹ • timePhase A p D w
    (∑ i,π i)=1 ∧ π ᵥ* phaseGenerator A = 0 := by
  dsimp only
  constructor
  · simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,inv_mul_cancel₀ h]
  · rw [smul_vecMul,timePhase_balance A p v D proper w inv,smul_zero]

end LeanQueueingTheory.Queue.VacationBoundary
