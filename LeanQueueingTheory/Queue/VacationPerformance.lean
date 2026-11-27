import LeanQueueingTheory.Queue.VacationPotentialBlocks

/-! # The service-end mean-wait formula and the two utilization denominators -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Set Matrix Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

theorem level_project (m : Stage) (a : I) : (∑ n,levelTime A p D w m (n,a))=cycleOccup A p D w m a := by
  cases m <;> simp [levelTime,cycleOccup,duration,project]

theorem level_clock :
    (∑ m,∑ y : Level (k+1) × I,levelTime A p D w m y)=∑ a,timePhase A p D w a := by
  simp only [Fintype.sum_prod_type,timePhase,Finset.sum_apply]
  rw [Finset.sum_comm (f:=fun a m => cycleOccup A p D w m a)]
  simp_rw [Finset.sum_comm (f:=fun n a => levelTime A p D w _ (n,a)),level_project]

theorem total_population (inv : w ᵥ* embedded A p v D=w) :
    (∑ m,∑ y : Level (k+1) × I,levelTime A p D w m y*populationValue y)=
      queuedArea A p D w+(∑ x,starts w busy x)*periodMean D.service := by
  rw [queuedArea,busy_area A p v D w inv,stages]
  have z (m : Stage) (hm : m=closing ∨ m=standby) :
      (∑ y : Level (k+1) × I,levelTime A p D w m y*populationValue y)=0 := by
    apply Finset.sum_eq_zero; rintro ⟨n,a⟩ _
    by_cases hn:n=0 <;> simp [levelTime,hm,hn,populationValue]
  rw [z closing (by simp),z standby (by simp)]; simp only [dotProduct]; ring

theorem partial_wait_ends (proper : IsUnit (A.jump .partialBatch 0 0)) (hw : ∀ x,0≤w x)
    (inv : w ᵥ* embedded A .partialBatch v D=w) :
    let T:=∑ a,timePhase A .partialBatch D w a
    let served:=∑ x,starts w busy x
    firstMoment (waitLaw A .partialBatch D w .customer)=ENNReal.ofReal
      ((k+1:ℝ)*T-(∑ y : Level (k+1) × I,ending A .partialBatch D w busy y.1 y.2*
        ((∑ j ∈ Finset.range (k+1-y.1.val+1),arrivalPotential A j *ᵥ (fun _ => (1:ℝ))) y.2))-served*periodMean D.service)/
        ENNReal.ofReal served := by
  dsimp only
  have dist:=deficit_balance A v D w proper inv
  simp_rw [prefix_blocks] at dist
  have pop:=total_population A .partialBatch v D w inv
  simp only [populationValue] at pop
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,level_clock] at dist
  rw [little_wait A .partialBatch v D w proper hw inv]; congr 2; linarith

noncomputable def modeTime (m : Stage) := ∑ a,cycleOccup A p D w m a

noncomputable def utilization (includeSetup : Bool) :=
  let t:=modeTime A p D w
  t busy/(t closing+t vacation+(if includeSetup then t setup else 0)+t busy)

theorem utilization_order (proper : IsUnit (A.jump p 0 0)) (hw : ∀ x,0≤w x)
    (served : 0<modeTime A p D w busy) (startup : 0<modeTime A p D w setup) :
    utilization A p D w true<utilization A p D w false := by
  have nn (m) : 0≤modeTime A p D w m:=Finset.sum_nonneg fun a _ => occupation_nonneg A p D proper w hw m a
  simp only [utilization,Bool.false_eq_true,if_false,if_true,add_zero]
  exact div_lt_div_of_pos_left served (by linarith [nn closing,nn vacation]) (by linarith)

end LeanQueueingTheory.Queue.VacationBoundary
