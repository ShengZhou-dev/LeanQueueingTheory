import LeanQueueingTheory.Queue.VacationThroughput

/-! # Stationary drift for arbitrary functions of buffer occupancy -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

def value (F : ℕ → ℝ) (x : Level (k+1) × I) := F x.1.val
noncomputable def drift (F : ℕ → ℝ) := (A.arrivalChain p).G *ᵥ value F
noncomputable def terminalValue (m : Stage) (F : ℕ → ℝ) :=
  ∑ y : Level (k+1) × I,ending A p D w m y.1 y.2 * value F y

omit [DecidableEq I] in
theorem drift_marks (F : ℕ → ℝ) (n : Level (k+1)) (a : I) : drift A p F (n,a)=
    ∑ b,∑ j,A.batch j a b*(F (n.val+admitted p n (j.val+1))-F n.val) := by
  have adjust : drift A p F (n,a)=∑ y : Level (k+1) × I,A.jump p n y.1 a y.2*(F y.1.val-F n.val) := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,A.row,zero_mul,sub_zero]; rfl
  rw [adjust,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  simp only [Input.jump,add_mul,Finset.sum_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  rw [Finset.sum_comm (f:=fun m j => if target p n (j.val+1)=m then A.batch j a b*(F m.val-F n.val) else 0)]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,sub_self,mul_zero,zero_add,admitted,Nat.add_sub_of_le (target_ge p n _)]

theorem during_ordinary (F : ℕ → ℝ) (L : PeriodLaw) (u : Level (k+1) × I → ℝ) :
    (u ᵥ* (A.arrivalChain p).residual L 0) ⬝ᵥ drift A p F=
      (u ᵥ* (A.arrivalChain p).terminal L) ⬝ᵥ value F-u ⬝ᵥ value F := by
  rw [drift,dotProduct_mulVec,vecMul_vecMul]
  have eq:=(A.arrivalChain p).residual_balance L (θ:=0) le_rfl
  simp [durationTransform] at eq; rw [eq,vecMul_sub,vecMul_one,sub_dotProduct]

private theorem empty_reward (F : ℕ → ℝ) (zero : F 0=0) (m : Stage) (U : Matrix I I ℝ)
    (H : Level (k+1) → Matrix I I ℝ)
    (stop : ∀ n,n≠0 → U*A.jump p 0 n=H n)
    (he : ∀ x : Level (k+1) × I,∀ y : Level (k+1) × I,endpoint A p D ((m,x.1),x.2) y=H y.1 x.2 y.2) :
    (project (starts w m) ᵥ* U) ⬝ᵥ (fun b => drift A p F (0,b))=terminalValue A p D w m F := by
  have row (a : I) : (∑ b,U a b*drift A p F (0,b))=∑ n : Level (k+1),∑ b,H n a b*F n.val := by
    simp only [drift,mulVec,dotProduct,Fintype.sum_prod_type,Input.arrivalChain,value,Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n _
    by_cases hn:n=0
    · simp [hn,zero]
    · rw [←stop n hn]; simp only [Matrix.mul_apply,Finset.sum_mul,mul_assoc]; exact Finset.sum_comm
  rw [←dotProduct_mulVec,terminalValue,end_test]
  simp only [mulVec,dotProduct,row,project,Finset.sum_mul,he,Fintype.sum_prod_type,value]
  exact Finset.sum_comm

theorem start_empty_value (inv : w ᵥ* embedded A p v D=w) (F : ℕ → ℝ) (zero : F 0=0)
    (m : Stage) (hm : m=closing ∨ m=standby ∨ m=vacation) : starts w m ⬝ᵥ value F=0 := by
  apply Finset.sum_eq_zero; rintro ⟨n,a⟩ _
  by_cases hn:n=0
  · simp [value,hn,zero]
  · have no : ¬admissible (m,n) := by rcases hm with rfl|rfl|rfl <;> exact hn
    rw [starts,valid_entry A p v D w inv ((m,n),a) no,zero_mul]

theorem reward_mode (inv : w ᵥ* embedded A p v D=w) (F : ℕ → ℝ) (zero : F 0=0) (m : Stage) :
    levelTime A p D w m ⬝ᵥ drift A p F=terminalValue A p D w m F-starts w m ⬝ᵥ value F := by
  by_cases hm : m=closing ∨ m=standby
  · have e : m=closing ∨ m=standby ∨ m=vacation := by tauto
    rw [start_empty_value A p v D w inv F zero m e,sub_zero]
    have focus : levelTime A p D w m ⬝ᵥ drift A p F=∑ b,cycleOccup A p D w m b*drift A p F (0,b) := by
      simp only [dotProduct,Fintype.sum_prod_type,levelTime,if_pos hm,ite_mul,zero_mul]
      rw [Finset.sum_comm]; simp
    rw [focus]
    rcases hm with rfl|rfl
    · exact empty_reward A p D w F zero closing _ _ (fun n hn => (A.interrupted p D.closing (n:=n) hn).symm) (fun _ _ => rfl)
    · exact empty_reward A p D w F zero standby _ _ (fun n hn => (if_neg hn : A.idleFirst p n=_).symm) (fun _ _ => rfl)
  · have ho : m=vacation ∨ m=setup ∨ m=busy := by cases m <;> simp_all
    have e : levelTime A p D w m=starts w m ᵥ* (A.arrivalChain p).residual (duration D m) 0 := funext fun _ => if_neg hm
    simp only [e,terminalValue,ordinary_end A p v D w inv m ho]; exact during_ordinary A p F _ _

theorem next_value (inv : w ᵥ* embedded A p v D=w) (F : ℕ → ℝ) :
    (∑ m,starts w m ⬝ᵥ value F)=
    ∑ m,∑ y : Level (k+1) × I,ending A p D w m y.1 y.2*F (leave v m y.1).2.val := by
  have e:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun b _ => boundary_test A p v D w inv (fun s => F s.2.val) b)
  simp only [Fintype.sum_prod_type] at e
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun b m => ∑ n,ending A p D w m n b*F (leave v m n).2.val)] at e
  simp_rw [Finset.sum_comm (f:=fun b n => w ((_,n),b)*F ((n:Level (k+1)).val)),
    Finset.sum_comm (f:=fun b n => ending A p D w _ n b*F (leave v _ n).2.val)] at e
  simpa only [starts,dotProduct,value,Fintype.sum_prod_type] using e

end LeanQueueingTheory.Queue.VacationBoundary
