import LeanQueueingTheory.Queue.VacationStateBalance

/-! # Partial-batch potential below capacity and the service-end form of mean waiting -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open Matrix BatchAdmission Stage
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ} (A : Input I K)

noncomputable def deficitPotential : ℕ → I → ℝ
  | 0 => 0
  | d+1 => (-A.silent)⁻¹ *ᵥ ((fun _ => (d+1:ℝ))+
      ∑ j : Level K,A.batch j *ᵥ deficitPotential (d-j.val))
termination_by d => d

noncomputable def capacityTest (y : Level K × I) := deficitPotential A (K-y.1.val) y.2

theorem potential_step (regular : IsUnit A.silent) (d : ℕ) :
    (-A.silent) *ᵥ deficitPotential A (d+1)=
      (fun _ => (d+1:ℝ))+∑ j : Level K,A.batch j *ᵥ deficitPotential A (d-j.val) := by
  rw [deficitPotential,mulVec_mulVec,mul_nonsing_inv _ ((-A.silent).isUnit_iff_isUnit_det.mp regular.neg),one_mulVec]

theorem deficit_drift (regular : IsUnit A.silent) (y : Level K × I) :
    ((A.arrivalChain .partialBatch).G *ᵥ capacityTest A) y= (y.1.val:ℝ)-K := by
  rcases y with ⟨n,a⟩
  have h (j : Level K) : K-(target .partialBatch n (j.val+1)).val=K-n.val-(j.val+1) := by
    change K-min K (n.val+(j.val+1))=_; omega
  have applyG (f : Level K × I → ℝ) :
      ((A.arrivalChain .partialBatch).G *ᵥ f) (n,a)=
      (∑ b,A.silent a b*f (n,b))+∑ j : Level K,∑ b,A.batch j a b*f (target .partialBatch n (j.val+1),b) := by
    simp only [mulVec,dotProduct,Input.arrivalChain,Fintype.sum_prod_type,Input.jump,add_mul,Finset.sum_mul,
      Finset.sum_add_distrib,ite_mul,zero_mul]
    congr 1
    · rw [Finset.sum_comm]; simp
    · simp_rw [Finset.sum_comm (f:=fun (b : I) (j : Level K) => if target .partialBatch n (j.val+1)=_ then A.batch j a b*f (_,b) else 0)]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]; simp
  rw [applyG]; simp only [capacityTest,h]
  by_cases full:n.val=K
  · simp [full,deficitPotential]
  · have lt:n.val<K := by have := n.isLt; omega
    let d:=K-n.val-1
    have eq : K-n.val=d+1 := by dsimp [d]; omega
    have bal:=congrFun (potential_step A regular d) a
    simp only [Pi.add_apply,Finset.sum_apply,mulVec,dotProduct,Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib] at bal
    simp only [eq,Nat.add_sub_add_right]
    have bound : (K:ℝ)=n.val+d+1 := by exact_mod_cast (show K=n.val+d+1 by omega)
    linarith

/-- Q-prefix acting on the all-ones vector, indexed by the current shortfall minus one. -/
noncomputable def prefixTime (d : ℕ) := deficitPotential A (d+1)-deficitPotential A d

variable {k : ℕ} (A : Input I (k+1)) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

theorem deficit_balance (proper : IsUnit (A.jump .partialBatch 0 0)) (inv : w ᵥ* embedded A .partialBatch v D=w) :
    (∑ m,∑ y : Level (k+1) × I,levelTime A .partialBatch D w m y*((k+1:ℝ)-y.1.val))=
    ∑ y : Level (k+1) × I,ending A .partialBatch D w busy y.1 y.2*prefixTime A (k+1-y.1.val) y.2 := by
  have zero : (0:Level (k+1))≠Fin.last (k+1) := by simp [Fin.ext_iff]
  have reg : IsUnit A.silent := by simpa [A.partial_diagonal,zero] using proper
  have e:=stationary_test A .partialBatch v D w proper inv (capacityTest A)
  have d (y : Level (k+1) × I) : ending A .partialBatch D w busy y.1 y.2 *
      (capacityTest A y-capacityTest A ((leave v busy y.1).2,y.2))=
      -(ending A .partialBatch D w busy y.1 y.2*prefixTime A (k+1-y.1.val) y.2) := by
    rcases y with ⟨n,b⟩
    by_cases z:n=0
    · subst n; simp [empty_ending A .partialBatch v D w inv busy (by simp) b]
    · have hn:=leave_count v busy n
      simp only [true_and,if_pos z] at hn
      have step : (leave v busy n).2.val+1=n.val := by exact_mod_cast (show ((leave v busy n).2.val:ℝ)+1=n.val by linarith)
      have dist : k+1-(leave v busy n).2.val=(k+1-n.val)+1 := by have := n.isLt; omega
      simp only [capacityTest,prefixTime,Pi.sub_apply,dist]; ring
  simp only [dotProduct,deficit_drift A reg,d,Finset.sum_neg_distrib,Nat.cast_add,Nat.cast_one] at e
  rw [←neg_inj,←e]; simp only [←Finset.sum_neg_distrib,←mul_neg,neg_sub]

end LeanQueueingTheory.Queue.VacationBoundary
