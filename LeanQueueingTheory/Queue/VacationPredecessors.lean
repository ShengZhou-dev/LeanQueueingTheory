import LeanQueueingTheory.Queue.VacationRewardBalance
import LeanQueueingTheory.Queue.VacationWaitMoment

/-! # Counting all service predecessors and all fresh setups in the waiting cohort -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage NormedSpace
open scoped ENNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

noncomputable def pairs (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)-1)/2

theorem pairs_add (n d : ℕ) : pairs (n+d)-pairs n=n*d+pairs d := by simp [pairs]; ring

theorem sum_positions (d : ℕ) : (∑ l ∈ Finset.range d,(l:ℝ))=pairs d := by
  induction d with
  | zero => simp [pairs]
  | succ d ih => rw [Finset.sum_range_succ,ih]; simp [pairs]; ring

private theorem leave_pairs (m : Stage) (n : Level (k+1)) :
    pairs n.val-pairs (leave v m n).2.val=if m=busy ∧ n≠0 then (n.val:ℝ)-1 else 0 := by
  have e:=leave_count v m n
  by_cases h:m=busy ∧ n≠0
  · rw [if_pos h] at e ⊢
    have eq : ((leave v m n).2.val:ℝ)=(n.val:ℝ)-1 := by linarith
    simp only [pairs,eq]; ring
  · rw [if_neg h] at e ⊢
    simp [pairs,sub_eq_zero.mp e]

theorem pair_balance (proper : IsUnit (A.jump p 0 0)) (inv : w ᵥ* embedded A p v D=w) :
    (∑ m,levelTime A p D w m ⬝ᵥ drift A p pairs)=endMoment A p D w busy-∑ x,starts w busy x := by
  simp_rw [reward_mode A p v D w inv pairs (by simp [pairs])]
  rw [Finset.sum_sub_distrib,next_value A p v D w inv pairs,←Finset.sum_sub_distrib]
  have dif (m : Stage) : terminalValue A p D w m pairs-
      (∑ y : Level (k+1) × I,ending A p D w m y.1 y.2*pairs (leave v m y.1).2.val)=
      if m=busy then endMoment A p D w busy-∑ x,starts w busy x else 0 := by
    rw [terminalValue,←Finset.sum_sub_distrib]; simp only [value,←mul_sub,leave_pairs]
    by_cases e:m=busy
    · subst m; rw [if_pos rfl,endMoment,←busy_ends A p D w proper busy,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; rintro ⟨n,b⟩ _
      by_cases hn:n=0
      · subst n; simp [empty_ending A p v D w inv busy (by simp) b]
      · simp [hn,populationValue,mul_sub]
    · simp [e]
  simp [dif]

theorem setup_predecessors (inv : w ᵥ* embedded A p v D=w) :
    (levelTime A p D w vacation ⬝ᵥ gain A p)+(levelTime A p D w standby ⬝ᵥ gain A p)=
      starts w setup ⬝ᵥ populationValue := by
  rw [mode_gain A p v D w inv,mode_gain A p v D w inv,empty_start A p v D w inv standby (by simp)]
  have ev:=start_empty_value A p v D w inv (fun n => (n:ℝ)) (by simp) vacation (by simp)
  change starts w vacation ⬝ᵥ populationValue=0 at ev
  rw [ev,sub_zero,sub_zero,endMoment,endMoment,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; rintro ⟨n,b⟩ _
  by_cases hn:n=0
  · simp [hn,populationValue]
  · have eq:=entries A p v D w inv (setup,n) (show admissible (setup,n) from hn) b
    change w ((setup,n),b)=ending A p D w vacation n b+ending A p D w standby n b at eq
    simp only [starts,eq,add_mul]

theorem no_empty_busy (inv : w ᵥ* embedded A p v D=w) (a : I) : levelTime A p D w busy (0,a)=0 := by
  change (starts w busy ᵥ* (A.arrivalChain p).residual D.service 0) (0,a)=0
  apply Finset.sum_eq_zero; rintro ⟨n,b⟩ _
  by_cases hn:n=0
  · subst n; rw [starts,valid_entry A p v D w inv _ (by simp [admissible]),zero_mul]
  · have lt : (0:Level (k+1))<n:=Fin.pos_iff_ne_zero.mpr hn
    have tri (t : ℝ) : (t • (A.arrivalChain p).G).BlockTriangular Prod.fst := by
      intro ⟨i,x⟩ ⟨j,y⟩ h; change t*A.jump p i j x y=0; rw [A.lower p h]; simp
    have eg (t : ℝ) : exp (t • (A.arrivalChain p).G) (n,b) (0,a)=0 := (tri t).exp lt
    simp [residual_entry _ _ le_rfl,eg]

end LeanQueueingTheory.Queue.VacationBoundary
