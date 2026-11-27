import LeanQueueingTheory.Queue.VacationLittle

/-! # Full level-and-phase balance summed over the five modes -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

private theorem start_at_empty (inv : w ᵥ* embedded A p v D=w) (m : Stage) (hm : m=closing ∨ m=standby)
    (n : Level (k+1)) (b : I) :
    starts w m (n,b) = if n=0 then project (starts w m) b else 0 := by
  have hn (j : Level (k+1)) (ne : j≠0) : starts w m (j,b)=0 :=
    valid_entry A p v D w inv ((m,j),b) (by rcases hm with rfl|rfl <;> exact ne)
  by_cases e:n=0
  · subst n; simp only [if_true,project]
    exact (Finset.sum_eq_single 0 (fun j _ ne => hn j ne) (by simp)).symm
  · simp [e,hn n e]

private theorem empty_row (inv : w ᵥ* embedded A p v D=w) (m : Stage) (hm : m=closing ∨ m=standby)
    (U : Matrix I I ℝ) (H : Level (k+1) → Matrix I I ℝ)
    (occup : cycleOccup A p D w m=project (starts w m) ᵥ* U)
    (he : ∀ l a n b, endpoint A p D ((m,l),a) (n,b)=H n a b)
    (block : ∀ n,U*A.jump p 0 n=H n-(if n=0 then 1 else 0)) (y : Level (k+1) × I) :
    (levelTime A p D w m ᵥ* (A.arrivalChain p).G) y=ending A p D w m y.1 y.2-starts w m y := by
  rcases y with ⟨n,b⟩
  have en : ending A p D w m n b=(project (starts w m) ᵥ* H n) b := by
    simp only [ending,he,project,vecMul,dotProduct,Finset.sum_mul,starts]; exact Finset.sum_comm
  have l : (levelTime A p D w m ᵥ* (A.arrivalChain p).G) (n,b)=(cycleOccup A p D w m ᵥ* A.jump p 0 n) b := by
    simp only [Input.arrivalChain,vecMul,dotProduct,Fintype.sum_prod_type,levelTime,if_pos hm,ite_mul,zero_mul]
    rw [Finset.sum_comm]; simp
  rw [l,occup,vecMul_vecMul,block,vecMul_sub,Pi.sub_apply,en,start_at_empty A p v D w inv m hm]
  by_cases z:n=0 <;> simp [z]

theorem state_row (proper : IsUnit (A.jump p 0 0)) (inv : w ᵥ* embedded A p v D=w) (m : Stage) (y : Level (k+1) × I) :
    (levelTime A p D w m ᵥ* (A.arrivalChain p).G) y=ending A p D w m y.1 y.2-starts w m y := by
  by_cases hm : m=closing ∨ m=standby
  · rcases hm with rfl|rfl
    · refine empty_row A p v D w inv _ (by simp) (A.closeOccup p D.closing 0) (A.closeTerminal p D.closing)
        rfl (fun _ _ _ _ => rfl) (fun n => ?_) y
      by_cases z:n=0
      · subst n; simpa [durationTransform] using A.successful p D.closing (θ:=0) le_rfl
      · simp [z,A.interrupted p D.closing z]
    · refine empty_row A p v D w inv _ (by simp) (A.emptyPotential p) (A.idleFirst p)
        rfl (fun _ _ _ _ => rfl) (fun n => ?_) y
      by_cases z:n=0
      · subst n
        have h:=nonsing_inv_mul (-(A.jump p 0 0)) ((-(A.jump p 0 0)).isUnit_iff_isUnit_det.mp proper.neg)
        rw [Matrix.mul_neg] at h
        simpa [Input.idleFirst,Input.emptyPotential] using neg_eq_iff_eq_neg.mp h
      · simp [Input.idleFirst,z]
  · have ho : ordinary m := by cases m <;> simp_all [ordinary]
    have l : levelTime A p D w m=starts w m ᵥ* (A.arrivalChain p).residual (duration D m) 0 := funext fun _ => if_neg hm
    have eq:=(A.arrivalChain p).residual_balance (duration D m) (θ:=0) le_rfl
    simp [durationTransform] at eq
    rw [l,vecMul_vecMul,eq,vecMul_sub,Pi.sub_apply,vecMul_one,ordinary_end A p v D w inv m ho]

theorem stationary_test (proper : IsUnit (A.jump p 0 0)) (inv : w ᵥ* embedded A p v D=w)
    (f : Level (k+1) × I → ℝ) :
    (∑ m,levelTime A p D w m ⬝ᵥ ((A.arrivalChain p).G *ᵥ f))=
      ∑ y : Level (k+1) × I,ending A p D w busy y.1 y.2*(f y-f ((leave v busy y.1).2,y.2)) := by
  have start : (∑ m,starts w m ⬝ᵥ f)=∑ m,∑ y : Level (k+1) × I,ending A p D w m y.1 y.2*f ((leave v m y.1).2,y.2) := by
    have e:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun b _ => boundary_test A p v D w inv (fun s => f (s.2,b)) b)
    simp only [Fintype.sum_prod_type] at e
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun b m => ∑ n,ending A p D w m n b*f ((leave v m n).2,b))] at e
    simp_rw [Finset.sum_comm (f:=fun b n => w ((_,n),b)*f (n,b)),Finset.sum_comm (f:=fun b n => ending A p D w _ n b*f ((leave v _ n).2,b))] at e
    simpa only [starts,dotProduct,Fintype.sum_prod_type] using e
  have md (m) : levelTime A p D w m ⬝ᵥ ((A.arrivalChain p).G *ᵥ f)=
      (∑ y : Level (k+1) × I,ending A p D w m y.1 y.2*f y)-starts w m ⬝ᵥ f := by
    rw [dotProduct_mulVec]
    simp only [dotProduct,state_row A p v D w proper inv,sub_mul,Finset.sum_sub_distrib]
  simp_rw [md]; rw [Finset.sum_sub_distrib,start,←Finset.sum_sub_distrib]
  have zero (m) (ne:m≠busy) (n : Level (k+1)) : (leave v m n).2=n := by
    have e:=leave_count v m n
    rw [if_neg (fun h => ne h.1)] at e
    exact Fin.ext (by exact_mod_cast (sub_eq_zero.mp e).symm)
  rw [Finset.sum_eq_single busy]
  · simp only [←Finset.sum_sub_distrib,←mul_sub]
  · intro m _ hm; simp [zero m hm]
  · simp

end LeanQueueingTheory.Queue.VacationBoundary
