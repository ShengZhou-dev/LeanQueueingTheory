import LeanQueueingTheory.Queue.VacationLabelMean
import LeanQueueingTheory.Queue.VacationLossLaw

/-! # Total waiting reward of a cohort in the embedded stationary system -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

theorem stage_wait (proper : IsUnit (A.jump p 0 0)) (hw : ∀ x,0≤w x) (m : Stage) :
    let R (y : Level (k+1) × I) := atLevel A p D w m y.1 y.2
    (∑ y : Level (k+1) × I,∑ b,∑ j,ENNReal.ofReal (A.batch j y.2 b)*
      firstMoment (waitingLabels D .customer m y.1.val (admitted p y.1 (j.val+1)) (R y)))=
    ENNReal.ofReal (residualCost A p D w m+levelTime A p D w m ⬝ᵥ freshCost A p D m) := by
  dsimp only
  simp_rw [local_mean A p D w proper hw m]
  rw [Finset.sum_add_distrib,(residual_customers A p D w hw m).2]
  have nn (y) := mul_nonneg (level_nonneg A p D w proper hw m y) (fresh_cost_nonneg A p D m y)
  rw [←ENNReal.ofReal_sum_of_nonneg (fun y _ => nn y)]
  exact (ENNReal.ofReal_add (residual_customers A p D w hw m).1 (Finset.sum_nonneg (fun y _ => nn y))).symm

theorem cohort_wait (proper : IsUnit (A.jump p 0 0)) (hw : ∀ x,0≤w x) :
    (∑ b,firstMoment (waitingRate A p D w .customer b))=
    ENNReal.ofReal (∑ m,(residualCost A p D w m+levelTime A p D w m ⬝ᵥ freshCost A p D m)) := by
  simp only [waitingRate,first_sum,first_smul]
  rw [Finset.sum_comm,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have e (m) := stage_wait A p D w proper hw m
  simp only [Fintype.sum_prod_type] at e
  dsimp only at *
  simp_rw [e]
  exact (ENNReal.ofReal_sum_of_nonneg (fun m _ => add_nonneg (residual_customers A p D w hw m).1
    (Finset.sum_nonneg (fun y _ => mul_nonneg (level_nonneg A p D w proper hw m y) (fresh_cost_nonneg A p D m y))))).symm

theorem predecessor_drift (inv : w ᵥ* embedded A p v D=w) (m : Stage) :
    levelTime A p D w m ⬝ᵥ serviceMarks A p m=
    levelTime A p D w m ⬝ᵥ drift A p pairs-(if m=busy then levelTime A p D w m ⬝ᵥ gain A p else 0) := by
  by_cases busyMode:m=busy
  · subst m; rw [if_pos rfl,←dotProduct_sub]
    apply Finset.sum_congr rfl; rintro ⟨n,a⟩ _
    by_cases hn:n=0
    · subst n; simp [no_empty_busy A p v D w inv]
    · congr 1
      have pos : 1≤n.val:=Fin.pos_iff_ne_zero.mpr hn
      simp only [Pi.sub_apply,drift_marks,gain_rate,serviceMarks,predecessors_real,ahead,if_true,Nat.cast_sub pos,Nat.cast_one,←Finset.sum_sub_distrib,pairs_add]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro j _; ring
  · rw [if_neg busyMode,sub_zero]
    apply Finset.sum_congr rfl; rintro ⟨n,a⟩ _; congr 1
    simp only [serviceMarks,drift_marks,predecessors_real,pairs_add,ahead,if_neg busyMode,mul_comm]

theorem service_predecessors (proper : IsUnit (A.jump p 0 0)) (inv : w ᵥ* embedded A p v D=w) :
    (∑ m,levelTime A p D w m ⬝ᵥ serviceMarks A p m)=starts w busy ⬝ᵥ populationValue-∑ x,starts w busy x := by
  simp_rw [predecessor_drift A p v D w inv]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',pair_balance A p v D w proper inv]
  simp only [Finset.mem_univ,if_true,mode_gain A p v D w inv]; abel

end LeanQueueingTheory.Queue.VacationBoundary
