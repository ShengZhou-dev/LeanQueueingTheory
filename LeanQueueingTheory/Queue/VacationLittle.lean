import LeanQueueingTheory.Queue.VacationCohortMean

/-! # Little's waiting-time formula from the actual admitted waiting law -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

/-- Expected customer-time spent waiting in one embedded step. The customer
currently being served contributes no waiting time. -/
noncomputable def queuedArea := levelTime A p D w vacation ⬝ᵥ populationValue+
    levelTime A p D w setup ⬝ᵥ populationValue+
    ∑ y : Level (k+1) × I,levelTime A p D w busy y*((y.1.val-1:ℕ):ℝ)

theorem busy_area (inv : w ᵥ* embedded A p v D=w) :
    (∑ y : Level (k+1) × I,levelTime A p D w busy y*((y.1.val-1:ℕ):ℝ))=
    levelTime A p D w busy ⬝ᵥ populationValue-(∑ x,starts w busy x)*periodMean D.service := by
  have mass : (∑ y : Level (k+1) × I,levelTime A p D w busy y)=(∑ x,starts w busy x)*periodMean D.service := by
    have e:=ordinary_time A p D w busy (by simp [ordinary])
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    exact e
  rw [←mass, dotProduct,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; rintro ⟨n,a⟩ _
  by_cases hn:n=0
  · subst n; simp [no_empty_busy A p v D w inv]
  · simp [populationValue,Nat.cast_sub (show 1≤n.val from Fin.pos_iff_ne_zero.mpr hn),mul_sub]

theorem queue_reward (proper : IsUnit (A.jump p 0 0)) (inv : w ᵥ* embedded A p v D=w) :
    (∑ m,(residualCost A p D w m+levelTime A p D w m ⬝ᵥ freshCost A p D m))=queuedArea A p D w := by
  have fresh (m) : levelTime A p D w m ⬝ᵥ freshCost A p D m=
      (levelTime A p D w m ⬝ᵥ gain A p)*freshSetup D m+
      (levelTime A p D w m ⬝ᵥ serviceMarks A p m)*periodMean D.service := by
    simp [freshCost,dotProduct,Finset.sum_mul,mul_add,Finset.sum_add_distrib,mul_assoc]
  have setupFlow : (∑ m,(levelTime A p D w m ⬝ᵥ gain A p)*freshSetup D m)=
      (starts w setup ⬝ᵥ populationValue)*periodMean D.setup := by
    rw [stages,←setup_predecessors A p v D w inv]; simp [freshSetup,needsSetup,add_mul]
  have emptyV:=start_empty_value A p v D w inv (fun n => (n:ℝ)) (by simp) vacation (by simp)
  change starts w vacation ⬝ᵥ populationValue=0 at emptyV
  simp only [fresh,Finset.sum_add_distrib,←Finset.sum_mul,service_predecessors A p v D w proper inv,setupFlow]
  rw [stages,queuedArea,busy_area A p v D w inv]
  simp [residualCost,duration,emptyV]; ring

/-- Since the finite buffer bounds queue occupancy, the mean of an admitted
wait is finite even for service, setup or vacation laws having infinite variance. -/
theorem little_wait (proper : IsUnit (A.jump p 0 0)) (hw : ∀ x,0≤w x)
    (inv : w ᵥ* embedded A p v D=w) :
    firstMoment (waitLaw A p D w .customer)=ENNReal.ofReal (queuedArea A p D w)/ENNReal.ofReal (∑ x,starts w busy x) := by
  rw [waitLaw,first_smul,first_sum,cohort_wait A p D w proper hw,queue_reward A p v D w proper inv]
  simp only [Measure.finsetSum_apply,customer_service_flux A p v D w proper hw inv,div_eq_mul_inv,mul_comm]

end LeanQueueingTheory.Queue.VacationBoundary
