import LeanQueueingTheory.Queue.VacationWaitLaw
import LeanQueueingTheory.Queue.VacationAdmissionRates

/-! # Calendar observation by mode, buffer level, arrival phase and residual time -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory ProbabilityTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}
variable (A : Input I K) (p : Policy) (D : Periods) (w : State K I → ℝ)

noncomputable def atLevel (m : Stage) (n : Level K) (a : I) : Measure ℝ≥0 :=
  if m=closing ∨ m=standby then
    if n=0 then ENNReal.ofReal (cycleOccup A p D w m a) • Measure.dirac 0 else 0
  else ∑ x : Level K × I, ENNReal.ofReal (starts w m x) •
    (A.arrivalChain p).residualLaw (duration D m) x (n,a)

instance (m : Stage) (n : Level K) (a : I) : IsFiniteMeasure (atLevel A p D w m n a) := by
  unfold atLevel; split
  · split
    · exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    · infer_instance
  · let (x : Level K × I) : IsFiniteMeasure (ENNReal.ofReal (starts w m x) •
      (A.arrivalChain p).residualLaw (duration D m) x (n,a)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance

theorem level_laplace (hw : ∀ x,0≤w x) (m : Stage) (n : Level K) (a : I) {θ : ℝ} (hθ : 0≤θ) :
    laplace (atLevel A p D w m n a) θ=
      if m=closing ∨ m=standby then
        if n=0 then ENNReal.ofReal (cycleOccup A p D w m a) else 0
      else ENNReal.ofReal (observed A p (duration D m) (starts w m) θ n a) := by
  unfold atLevel; split
  · split
    · rw [laplace_smul,laplace_dirac]; simp [discountValue]
    · simp [laplace]
  · rw [laplace_sum]; simp only [laplace_smul,residual_laplace _ _ hθ]
    change _ = ENNReal.ofReal (∑ x,starts w m x * (A.arrivalChain p).residual (duration D m) θ x (n,a))
    rw [ENNReal.ofReal_sum_of_nonneg (f:=fun x => starts w m x * (A.arrivalChain p).residual (duration D m) θ x (n,a)) (fun x _ => mul_nonneg (hw _) ((A.arrivalChain p).residual_nonneg _ hθ x _))]
    exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (p:=starts w m x) (hw _)).symm

theorem phase_mass (hw : ∀ x,0≤w x) (m : Stage) (a : I) :
    (∑ n, atLevel A p D w m n a univ)=ENNReal.ofReal (cycleOccup A p D w m a) := by
  simp_rw [←laplace_zero,level_laplace A p D w hw m _ a le_rfl]
  cases m with
  | closing | standby => simp
  | vacation | setup | busy =>
    simp only [reduceCtorEq,or_self,if_false]
    rw [←ENNReal.ofReal_sum_of_nonneg]
    · rfl
    · exact fun n _ => Finset.sum_nonneg (fun x _ => mul_nonneg (hw _) ((A.arrivalChain p).residual_nonneg _ le_rfl x (n,a)))

theorem time_mass (proper : IsUnit (A.jump p 0 0)) (hw : ∀ x,0≤w x) :
    (∑ a,∑ m,∑ n,atLevel A p D w m n a univ)=ENNReal.ofReal (∑ a,timePhase A p D w a) := by
  simp only [phase_mass A p D w hw,timePhase,Finset.sum_apply]
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg (fun m _ => occupation_nonneg A p D proper w hw m a))]
  exact Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_sum_of_nonneg (fun m _ => occupation_nonneg A p D proper w hw m a)).symm

end LeanQueueingTheory.Queue.VacationBoundary
