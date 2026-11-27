import LeanQueueingTheory.Queue.VacationPerformance

/-! # The arbitrary-time queue and phase probabilities from service-end rows -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open Matrix BatchAdmission Stage
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

noncomputable def calendarRow (n : Level (k+1)) (b : I) := ∑ m,levelTime A p D w m (n,b)
noncomputable def nextDeparture (n : Level (k+1)) (b : I) := higher (fun j => ending A p D w busy j b) n

theorem full_calendar (b : I) : calendarRow A p D w (Fin.last (k+1)) b=timePhase A p D w b-
    ∑ j : Fin (k+1),calendarRow A p D w j.castSucc b := by
  have e : (∑ n,calendarRow A p D w n b)=timePhase A p D w b := by
    simp only [calendarRow,timePhase,Finset.sum_apply]; rw [Finset.sum_comm]; simp only [level_project]
  rw [Fin.sum_univ_castSucc] at e; linarith

theorem calendar_balance (proper : IsUnit (A.jump p 0 0)) (inv : w ᵥ* embedded A p v D=w) (n : Level (k+1)) (b : I) :
    (∑ j,(calendarRow A p D w j ᵥ* A.jump p j n) b)=ending A p D w busy n b-nextDeparture A p D w n b := by
  let f (y : Level (k+1) × I) : ℝ:=if y=(n,b) then 1 else 0
  have col (x : Level (k+1) × I) : ((A.arrivalChain p).G *ᵥ f) x=A.jump p x.1 n x.2 b := by
    simp [f,mulVec,dotProduct,Input.arrivalChain,mul_ite]
  have e:=stationary_test A p v D w proper inv f
  simp only [dotProduct,col,mul_sub,Finset.sum_sub_distrib] at e
  have left : (∑ m,∑ x : Level (k+1) × I,levelTime A p D w m x*A.jump p x.1 n x.2 b)=
      ∑ j,(calendarRow A p D w j ᵥ* A.jump p j n) b := by
    simp only [Fintype.sum_prod_type,calendarRow,vecMul,dotProduct,Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [left] at e
  have picked : (∑ y : Level (k+1) × I,ending A p D w busy y.1 y.2*f y)=ending A p D w busy n b := by
    simp [f,mul_ite]
  rw [picked] at e
  have shift : (∑ y : Level (k+1) × I,ending A p D w busy y.1 y.2*f ((leave v busy y.1).2,y.2))=nextDeparture A p D w n b := by
    have one (j : Level (k+1)) : (∑ a,ending A p D w busy j a*f ((leave v busy j).2,a))=
        if j.val=n.val+1 then ending A p D w busy j b else 0 := by
      by_cases z:j=0
      · subst j; simp [empty_ending A p v D w inv busy (by simp)]
      · have pred:=leave_count v busy j
        rw [if_pos ⟨rfl,z⟩] at pred
        have natEq : (leave v busy j).2.val+1=j.val := by exact_mod_cast (show ((leave v busy j).2.val:ℝ)+1=j.val by linarith)
        have index : (leave v busy j).2=n ↔ j.val=n.val+1 := by rw [Fin.ext_iff]; omega
        simp [f,mul_ite,Prod.ext_iff,index,ite_and,Finset.sum_ite_irrel]
    rw [Fintype.sum_prod_type]; simp_rw [one]
    exact higher_sum _ n
  rwa [shift] at e

theorem calendar_step (proper : IsUnit (A.jump p 0 0)) (inv : w ᵥ* embedded A p v D=w) (n : Level (k+1)) :
    calendarRow A p D w n ᵥ* (-A.jump p n n)=
      (nextDeparture A p D w n-ending A p D w busy n)+∑ j ∈ Finset.Iio n,calendarRow A p D w j ᵥ* A.jump p j n := by
  ext b; let f (j : Level (k+1)) := (calendarRow A p D w j ᵥ* A.jump p j n) b
  have s : (∑ j,f j)=(∑ j ∈ Finset.Iio n,f j)+f n := by
    rw [add_comm (∑ j ∈ Finset.Iio n,f j) (f n),←Finset.sum_insert (s:=Finset.Iio n) (a:=n) (f:=f) (by simp)]
    symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj
    have lt : n<j := by simp at hj; omega
    simp [f,A.lower p lt]
  have eq:=calendar_balance A p v D w proper inv n b
  change (∑ j,f j)=_ at eq; rw [s] at eq
  simp only [vecMul_neg,Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
  change -f n=_+(∑ j ∈ Finset.Iio n,f j); linarith

theorem calendar_transfer (proper : IsUnit (A.jump p 0 0)) (inv : w ᵥ* embedded A p v D=w)
    (n : Level (k+1)) (U : Level (k+1) → Matrix I I ℝ) (regular : ∀ j≤n,(-A.jump p j j)*U j=1) :
    calendarRow A p D w n=∑ j,(nextDeparture A p D w j-ending A p D w busy j) ᵥ* transfer A p U j n := by
  apply expand_rows A p U
  intro j hj
  rw [←calendar_step A p v D w proper inv j,vecMul_vecMul,regular j hj,vecMul_one]

end LeanQueueingTheory.Queue.VacationBoundary
