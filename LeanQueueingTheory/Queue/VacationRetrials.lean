import LeanQueueingTheory.Queue.VacationCalendar
import LeanQueueingTheory.Markov.PhaseLyapunov

/-! # Repeated empty vacations and their finite phase resolvent -/
namespace LeanQueueingTheory.Queue.BatchAdmission.Input
open Markov Matrix MeasureTheory
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ} (A : Input I K) (p : Policy)
variable (D : PeriodLaw)

/-- Until the first admission, an ordinary vacation and a stopped closing
period have the same empty-to-empty phase kernel. -/
theorem empty_terminal (i j : I) :
    (A.arrivalChain p).terminal D (0,i) (0,j) = A.closeTerminal p D 0 i j := by
  rw [closeTerminal,ConservativeGenerator.terminal_entry,ConservativeGenerator.terminal_entry]
  exact integral_congr_ae (ae_of_all _ fun t => (A.same_level_exp p t 0 i j).trans (A.stopped_empty p t i j).symm)

/-- Transience of the empty generator and positive mean vacation time
suffice for the inverse used in the repeated-vacation equations. -/
theorem retry_unit (proper : IsUnit (A.jump p 0 0)) (mean : 0 < ∫ t,t ∂D.law) :
    IsUnit (1-A.closeTerminal p D 0) := by
  obtain ⟨w,hw,drift⟩ := PhaseType.drift_weight _ (A.diagonal_row p 0) proper
  have e := A.successful p D (θ := 0) le_rfl
  simp [ConservativeGenerator.durationTransform] at e
  have h : IsUnit (A.closeTerminal p D 0-1) := by
    refine PhaseType.unit_of_drift _ ?_ w hw ?_
    · intro i j ne
      simpa [Matrix.one_apply,ne,closeTerminal] using ((A.stop p).terminal_stochastic D (0,i)).1 (0,j)
    · intro i
      rw [←e,←Matrix.mulVec_mulVec]
      apply Finset.sum_neg'
      · intro j _
        exact mul_nonpos_of_nonneg_of_nonpos ((A.stop p).residual_nonneg D le_rfl _ _) (drift j).le
      · exact ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg ((A.stop p).diagonal_time_pos D mean (0,i)) (drift i)⟩
  simpa only [neg_sub] using h.neg

end LeanQueueingTheory.Queue.BatchAdmission.Input

namespace LeanQueueingTheory.Queue.VacationBoundary
open Markov BatchAdmission Stage Matrix MeasureTheory
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : BatchAdmission.Policy) (D : Periods)

theorem repeated_empty (proper : IsUnit (A.jump p 0 0)) (mean : 0 < ∫ t,t ∂D.vacation.law)
    (w : State (k+1) I → ℝ) (inv : w ᵥ* embedded A p .multiple D=w) :
    let e := ending A p D w
    let V := A.closeTerminal p D.vacation 0
    e vacation 0 = (e closing 0 ᵥ* V) ᵥ* (1-V)⁻¹ := by
  dsimp only
  apply VacationFlow.empty_retrials
  · intro b
    rw [ending,Finset.sum_eq_single 0]
    · apply Finset.sum_congr rfl; intro i _
      have en := entries A p .multiple D w inv (vacation,0) (show admissible (vacation,0) from rfl) i
      change w ((vacation,0),i)=_ at en
      simp only [if_true] at en
      rw [en]
      exact congrArg (_ * ·) (A.empty_terminal p D.vacation i b)
    · intro l _ ne
      apply Finset.sum_eq_zero; intro i _
      rw [valid_entry A p .multiple D w inv ((vacation,l),i) (show ¬admissible (vacation,l) from ne),zero_mul]
    · simp
  · exact Matrix.mul_nonsing_inv _ ((1-A.closeTerminal p D.vacation 0).isUnit_iff_isUnit_det.mp (A.retry_unit p D.vacation proper mean))

end LeanQueueingTheory.Queue.VacationBoundary
