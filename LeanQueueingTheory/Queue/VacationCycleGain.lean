import LeanQueueingTheory.Queue.VacationLevelDrift

/-! # Level balance for each of the five vacation-system modes -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}
variable (A : Input I K) (p : Policy) (D : Periods) (w : State K I → ℝ)

noncomputable def levelTime (m : Stage) (x : Level K × I) :=
  if m=closing ∨ m=standby then if x.1=0 then cycleOccup A p D w m x.2 else 0
  else (starts w m ᵥ* (A.arrivalChain p).residual (duration D m) 0) x

theorem level_mass (hw : ∀ x,0≤w x) (m : Stage) (n : Level K) (a : I) :
    atLevel A p D w m n a univ=ENNReal.ofReal (levelTime A p D w m (n,a)) := by
  rw [←laplace_zero,level_laplace A p D w hw m n a le_rfl]
  unfold levelTime
  split
  · split <;> simp
  · rfl

theorem level_nonneg (proper : IsUnit (A.jump p 0 0)) (hw : ∀ x,0≤w x) (m : Stage) (x : Level K × I) :
    0≤levelTime A p D w m x := by
  unfold levelTime; split
  · split
    · exact occupation_nonneg A p D proper w hw m x.2
    · rfl
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (hw _) ((A.arrivalChain p).residual_nonneg _ le_rfl y x)

noncomputable def endMoment (m : Stage) := ∑ y : Level K × I, ending A p D w m y.1 y.2 * populationValue y

theorem end_test (m : Stage) (f : Level K × I → ℝ) :
    (∑ y : Level K × I,ending A p D w m y.1 y.2*f y) =
    ∑ x : Level K × I,starts w m x*(∑ y,endpoint A p D ((m,x.1),x.2) y*f y) := by
  let E : Matrix (Level K × I) (Level K × I) ℝ := fun x y => endpoint A p D ((m,x.1),x.2) y
  have e (y : Level K × I) : ending A p D w m y.1 y.2=(starts w m ᵥ* E) y := by
    simp [ending,starts,E,vecMul,dotProduct,Fintype.sum_prod_type]
  simp_rw [e]; exact (dotProduct_mulVec (starts w m) E f).symm

theorem empty_end (m : Stage) (H : Level K → Matrix I I ℝ)
    (h : ∀ x : Level K × I,∀ y : Level K × I,endpoint A p D ((m,x.1),x.2) y=H y.1 x.2 y.2) :
    endMoment A p D w m=∑ a,project (starts w m) a*(∑ n : Level K,∑ b,H n a b*(n.val:ℝ)) := by
  rw [endMoment,end_test]; simp only [h,Fintype.sum_prod_type,populationValue,project,Finset.sum_mul]
  exact Finset.sum_comm

variable {k : ℕ} (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

theorem empty_start (inv : w ᵥ* embedded A p v D=w) (m : Stage) (hm : m=closing ∨ m=standby) :
    starts w m ⬝ᵥ populationValue=0 := by
  apply Finset.sum_eq_zero; rintro ⟨n,a⟩ _
  by_cases hn:n=0
  · simp [populationValue,hn]
  · have z : ¬admissible (m,n) := by rcases hm with rfl|rfl <;> exact hn
    rw [starts,valid_entry A p v D w inv ((m,n),a) z,zero_mul]

theorem mode_gain (inv : w ᵥ* embedded A p v D=w) (m : Stage) :
    levelTime A p D w m ⬝ᵥ gain A p=endMoment A p D w m-starts w m ⬝ᵥ populationValue := by
  by_cases hm : m=closing ∨ m=standby
  · rw [empty_start A p v D w inv m hm,sub_zero]
    have focus : levelTime A p D w m ⬝ᵥ gain A p=∑ b,cycleOccup A p D w m b*gain A p (0,b) := by
      simp only [dotProduct,Fintype.sum_prod_type,levelTime,if_pos hm,ite_mul,zero_mul]
      rw [Finset.sum_comm]; simp
    rw [focus]
    rcases hm with rfl|rfl
    · rw [empty_end A p D w closing (A.closeTerminal p D.closing) (fun _ _ => rfl),cycleOccup]
      change (_ ᵥ* A.closeOccup p D.closing 0) ⬝ᵥ (fun b => gain A p (0,b))=_
      rw [←dotProduct_mulVec]; simp only [dotProduct,mulVec,interrupted_gain]
    · rw [empty_end A p D w standby (A.idleFirst p) (fun _ _ => rfl),cycleOccup]
      change (_ ᵥ* A.emptyPotential p) ⬝ᵥ (fun b => gain A p (0,b))=_
      rw [←dotProduct_mulVec]; simp only [dotProduct,mulVec,idle_gain]
  · have ho : m=vacation ∨ m=setup ∨ m=busy := by cases m <;> simp_all
    have e : levelTime A p D w m=starts w m ᵥ* (A.arrivalChain p).residual (duration D m) 0 := funext fun x => if_neg hm
    simp only [e,endMoment,ordinary_end A p v D w inv m ho]
    exact ordinary_gain A p (duration D m) (starts w m)

end LeanQueueingTheory.Queue.VacationBoundary
