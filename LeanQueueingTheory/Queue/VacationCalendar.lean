import LeanQueueingTheory.Queue.VacationSystem
import LeanQueueingTheory.Queue.AdmissionRegularity

/-! # Positive calendar scale and stationary phase normalization -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open Markov BatchAdmission Matrix Stage MeasureTheory
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : BatchAdmission.Policy) (v : VacationFlow.Policy) (D : Periods)

def ordinary (m : Stage) := m=vacation ∨ m=setup ∨ m=busy

theorem ordinary_time (w : State (k+1) I → ℝ) (m : Stage) (hm : ordinary m) :
    ∑ b, cycleOccup A p D w m b = (∑ x,starts w m x)*(∫ t,t ∂(duration D m).law) := by
  rcases hm with rfl|rfl|rfl
  all_goals
    simp only [cycleOccup,project,duration,vecMul,dotProduct]
    rw [Finset.sum_comm,←Fintype.sum_prod_type (f := fun y => ∑ x, starts w _ x * (A.arrivalChain p).residual _ 0 x y),Finset.sum_comm]
    simp only [←Finset.mul_sum,ConservativeGenerator.time_row,Finset.sum_mul]

theorem ordinary_active (w : State (k+1) I → ℝ) (hw : ∀ x,0≤w x) (total : ∑ x,w x=1)
    (inv : w ᵥ* embedded A p v D=w) : ∃ m, ordinary m ∧ ∃ x,0 < starts w m x := by
  by_contra! h
  have vanish (m : Stage) (hm : ordinary m) (n : Level (k+1)) (a : I) : w ((m,n),a)=0 :=
    le_antisymm (h m hm (n,a)) (hw _)
  have e (m : Stage) (hm : ordinary m) (n : Level (k+1)) (b : I) : ending A p D w m n b=0 := by
    simp [ending,vanish m hm]
  have allzero (y : State (k+1) I) : w y=0 := by
    rcases y with ⟨⟨m,n⟩,b⟩
    cases m with
    | vacation | setup | busy => exact vanish _ (by simp [ordinary]) _ _
    | closing | standby =>
      rw [entries_from_end A p v D w inv]
      simp [fromEnd,e busy (by simp [ordinary]),e vacation (by simp [ordinary])]
  simp [allzero] at total

theorem calendar_positive (proper : IsUnit (A.jump p 0 0)) (w : State (k+1) I → ℝ)
    (hw : ∀ x,0≤w x) (total : ∑ x,w x=1) (inv : w ᵥ* embedded A p v D=w)
    (positive : ∀ m, ordinary m → 0 < ∫ t,t ∂(duration D m).law) :
    0 < ∑ b,timePhase A p D w b := by
  obtain ⟨m,hm,x,hx⟩ := ordinary_active A p v D w hw total inv
  have pos : 0 < ∑ x,starts w m x := hx.trans_le
    (Finset.single_le_sum (f := starts w m) (fun y _ => hw _) (Finset.mem_univ x))
  have le (b : I) : cycleOccup A p D w m b ≤ timePhase A p D w b := by
    rw [timePhase,Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => cycleOccup A p D w j b) (fun j _ => occupation_nonneg A p D proper w hw j b) (Finset.mem_univ _)
  have bound := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => le b)
  rw [ordinary_time A p D w m hm] at bound
  exact (mul_pos pos (positive m hm)).trans_le bound

theorem calendar_solution [Nonempty I] (proper : IsUnit (A.jump p 0 0))
    (positive : ∀ m, ordinary m → 0 < ∫ t,t ∂(duration D m).law) :
    ∃ w : State (k+1) I → ℝ, (∀ s,0≤w s) ∧ (∑ s,w s)=1 ∧ w ᵥ* embedded A p v D = w ∧
      let π := (∑ b,timePhase A p D w b)⁻¹ • timePhase A p D w
      (∀ b,0≤π b) ∧ (∑ b,π b)=1 ∧ π ᵥ* phaseGenerator A = 0 := by
  obtain ⟨w,hw,total,inv⟩ := stationary_exists A p v D proper
  have pos := calendar_positive A p v D proper w hw total inv positive
  refine ⟨w,hw,total,inv,fun b => mul_nonneg (inv_pos.mpr pos).le ?_,normalize A p v D proper w inv pos.ne'⟩
  rw [timePhase,Finset.sum_apply]
  exact Finset.sum_nonneg fun m _ => occupation_nonneg A p D proper w hw m b

end LeanQueueingTheory.Queue.VacationBoundary
