import LeanQueueingTheory.Queue.VacationCycleGain
import LeanQueueingTheory.Queue.VacationPalmWait

/-! # The effective arrival rate equals the service completion rate -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

/-- Testing the embedded invariant equation against a function of the next position. -/
theorem boundary_test (inv : w ᵥ* embedded A p v D=w) (f : Position (k+1) → ℝ) (b : I) :
    (∑ s,w (s,b)*f s)=∑ m,∑ n,ending A p D w m n b*f (leave v m n) := by
  simp_rw [arrival_balance A p v D w inv (_,b)]
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.sum_comm]; simp

theorem starts_next_level (inv : w ᵥ* embedded A p v D=w) :
    (∑ m,starts w m ⬝ᵥ populationValue)=
    ∑ m,∑ y : Level (k+1) × I,ending A p D w m y.1 y.2*((leave v m y.1).2.val:ℝ) := by
  have e:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun b _ =>
    boundary_test A p v D w inv (fun s => (s.2.val:ℝ)) b)
  simp only [Fintype.sum_prod_type] at e
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun b m => ∑ n,ending A p D w m n b*((leave v m n).2.val:ℝ))] at e
  simp_rw [Finset.sum_comm (f:=fun b n => w ((_,n),b)*((n:Level (k+1)).val:ℝ)),
    Finset.sum_comm (f:=fun b n => ending A p D w _ n b*((leave v _ n).2.val:ℝ))] at e
  simpa only [starts,dotProduct,populationValue,Fintype.sum_prod_type] using e

theorem leave_count (m : Stage) (n : Level (k+1)) :
    ((n.val:ℝ)-((leave v m n).2.val:ℝ))=if m=busy ∧ n≠0 then 1 else 0 := by
  have hn : (leave v m n).2.val + (if m=busy ∧ n≠0 then 1 else 0) = n.val := by
    by_cases e:n=0
    · subst n; cases m <;> simp [leave]
    · have pos : 0<n.val := Fin.pos_iff_ne_zero.mpr e
      cases m <;> simp [leave,e]
      split <;> simp_all <;> omega
  by_cases c : m=busy ∧ n≠0
  · rw [if_pos c] at hn ⊢
    have eq : (((leave v m n).2.val:ℝ)+1)=(n.val:ℝ) := by exact_mod_cast hn
    linarith
  · rw [if_neg c] at hn ⊢
    simp only [add_zero] at hn; rw [hn,sub_self]

theorem busy_ends (proper : IsUnit (A.jump p 0 0)) (m : Stage) :
    (∑ y : Level (k+1) × I,ending A p D w m y.1 y.2)=∑ x,starts w m x := by
  have row (x) := (endpoint_stochastic A p D proper x).2
  simpa only [mul_one,row] using end_test A p D w m (fun _ => 1)

theorem cycle_throughput (proper : IsUnit (A.jump p 0 0)) (inv : w ᵥ* embedded A p v D=w) :
    (∑ m,levelTime A p D w m ⬝ᵥ gain A p)=∑ x,starts w busy x := by
  simp_rw [mode_gain A p v D w inv]
  rw [Finset.sum_sub_distrib,starts_next_level A p v D w inv,←Finset.sum_sub_distrib]
  have dif (m : Stage) : endMoment A p D w m-
      (∑ y : Level (k+1) × I,ending A p D w m y.1 y.2*((leave v m y.1).2.val:ℝ))=
      if m=busy then ∑ x,starts w busy x else 0 := by
    rw [endMoment,←Finset.sum_sub_distrib]; simp only [populationValue,←mul_sub,leave_count]
    by_cases hm:m=busy
    · subst m; rw [if_pos rfl,←busy_ends A p D w proper busy]
      apply Finset.sum_congr rfl; rintro ⟨n,b⟩ _
      by_cases hn:n=0
      · subst n; simp [empty_ending A p v D w inv busy (by simp) b]
      · simp [hn]
    · simp [hm]
  simp [dif]

end LeanQueueingTheory.Queue.VacationBoundary
