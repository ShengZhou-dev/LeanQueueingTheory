import LeanQueueingTheory.Queue.VacationBoundaryRows

/-! # Calendar occupation and background-phase balance over a boundary cycle -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open Markov BatchAdmission Matrix Stage
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}
variable (A : Input I K) (p : BatchAdmission.Policy) (v : VacationFlow.Policy) (D : Periods)

noncomputable def phaseGenerator (A : Input I K) : Matrix I I ℝ :=
  fun a b => A.silent a b + ∑ r,A.batch r a b

omit [DecidableEq I] in
theorem phase_jump (i : Level K) (a b : I) : ∑ n, A.jump p i n a b = phaseGenerator A a b := by
  simp only [Input.jump,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_comm]; simp [phaseGenerator]

def project (f : Level K × I → ℝ) (b : I) := ∑ n, f (n,b)

omit [DecidableEq I] in
theorem projected_drift (f : Level K × I → ℝ) :
    project (f ᵥ* (A.arrivalChain p).G) = project f ᵥ* phaseGenerator A := by
  ext b
  simp only [project,vecMul,dotProduct,Fintype.sum_prod_type,Input.arrivalChain,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun n a => f (_,a)*A.jump p _ n a b),←Finset.mul_sum,phase_jump]
  exact Finset.sum_comm

def starts (w : State K I → ℝ) (m : Stage) (x : Level K × I) := w ((m,x.1),x.2)

noncomputable def cycleOccup (w : State K I → ℝ) : Stage → I → ℝ
  | closing => project (starts w closing) ᵥ* A.closeOccup p D.closing 0
  | standby => project (starts w standby) ᵥ* A.emptyPotential p
  | vacation => project (starts w vacation ᵥ* (A.arrivalChain p).residual D.vacation 0)
  | setup => project (starts w setup ᵥ* (A.arrivalChain p).residual D.setup 0)
  | busy => project (starts w busy ᵥ* (A.arrivalChain p).residual D.service 0)

noncomputable def projectedEnds (w : State K I → ℝ) (m : Stage) (b : I) :=
  ∑ n, ending A p D w m n b

theorem phase_conservation (w : State K I → ℝ) (inv : w ᵥ* embedded A p v D=w) :
    ∑ m, projectedEnds A p D w m = ∑ m, project (starts w m) := by
  ext b
  have h : (∑ s : Position K, w (s,b)) = ∑ s : Position K, ∑ m, ∑ n,
      if leave v m n=s then ending A p D w m n b else 0 :=
    Finset.sum_congr rfl fun s _ => arrival_balance A p v D w inv (s,b)
  conv_rhs at h => rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun (s : Position K) n => if leave v _ n=s then ending A p D w _ n b else 0)] at h
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  rw [Fintype.sum_prod_type] at h
  simpa only [Finset.sum_apply,project,starts,projectedEnds] using h.symm

theorem ordinary_drift (L : PeriodLaw) (u : Level K × I → ℝ) :
    project (u ᵥ* (A.arrivalChain p).residual L 0) ᵥ* phaseGenerator A =
      project (u ᵥ* (A.arrivalChain p).terminal L) - project u := by
  rw [←projected_drift A p,vecMul_vecMul]
  have e := (A.arrivalChain p).residual_balance L (θ := 0) le_rfl
  simp [ConservativeGenerator.durationTransform] at e
  rw [e,vecMul_sub,vecMul_one]
  ext b; simp [project,Finset.sum_sub_distrib]

theorem stopped_drift (D₀ : PeriodLaw) :
    A.closeOccup p D₀ 0 * phaseGenerator A =
      (∑ n, A.closeTerminal p D₀ n) - 1 := by
  ext a b
  have h (n : Level K) := A.close_balance p D₀ (θ := 0) le_rfl n a b
  simp only [zero_mul,zero_add] at h
  have hm : ∑ n, (A.closeOccup p D₀ 0 * A.jump p 0 n) a b =
      (A.closeOccup p D₀ 0 * phaseGenerator A) a b := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]; simp only [←Finset.mul_sum,phase_jump]
  rw [←hm]
  simp_rw [h]
  simp [Finset.sum_sub_distrib,ConservativeGenerator.durationTransform,Matrix.one_apply,Prod.mk.injEq,ite_and,Matrix.sum_apply]

theorem standby_drift (proper : IsUnit (A.jump p 0 0)) :
    A.emptyPotential p * phaseGenerator A = (∑ n, A.idleFirst p n)-1 := by
  have hm : ∑ n, A.emptyPotential p * A.jump p 0 n = A.emptyPotential p * phaseGenerator A := by
    rw [←Matrix.mul_sum]; congr 1; ext a b; simpa only [Matrix.sum_apply] using phase_jump A p 0 a b
  have diag : A.emptyPotential p * A.jump p 0 0 = -1 := by
    have h := Matrix.nonsing_inv_mul (-(A.jump p 0 0)) ((-(A.jump p 0 0)).isUnit_iff_isUnit_det.mp proper.neg)
    rw [Matrix.mul_neg] at h; exact neg_eq_iff_eq_neg.mp h
  rw [←hm,Fin.sum_univ_succ,Fin.sum_univ_succ,diag]; simp [Input.idleFirst,add_comm,sub_eq_add_neg]

end LeanQueueingTheory.Queue.VacationBoundary
