import LeanQueueingTheory.Queue.VacationPredecessors

/-! # Residual wait carried by actually admitted marks in each mode -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (D : Periods) (w : State (k+1) I → ℝ)

omit [DecidableEq I] in
theorem gain_nonneg (x : Level (k+1) × I) : 0≤gain A p x := by
  rcases x with ⟨n,a⟩; rw [gain_rate]
  exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => mul_nonneg (A.nonneg ..) (Nat.cast_nonneg _)

noncomputable def residualCost (m : Stage) :=
  if m=closing ∨ m=standby then 0 else
    levelTime A p D w m ⬝ᵥ populationValue-periodMean (duration D m)*(starts w m ⬝ᵥ populationValue)

theorem residual_customers (hw : ∀ x,0≤w x) (m : Stage) :
    0≤residualCost A p D w m ∧
    (∑ y : Level (k+1) × I,firstMoment (atLevel A p D w m y.1 y.2)*ENNReal.ofReal (gain A p y))=
      ENNReal.ofReal (residualCost A p D w m) := by
  by_cases stop : m=closing ∨ m=standby
  · rw [residualCost,if_pos stop]
    refine ⟨le_rfl,?_⟩; simp only [ENNReal.ofReal_zero]; apply Finset.sum_eq_zero; rintro ⟨n,b⟩ _
    simp only [atLevel,if_pos stop]; split <;> simp [firstMoment]
  · let L:=duration D m
    let u:=starts w m
    let P:=(A.arrivalChain p).residual L 0
    let d (x : Level (k+1) × I) := (P *ᵥ populationValue) x - periodMean L*populationValue x
    have row (x : Level (k+1) × I) := (A.arrivalChain p).sampled_residual L x populationValue (gain_nonneg A p)
    have nn (x : Level (k+1) × I) : 0≤u x*d x:=mul_nonneg (hw _) (row x).1
    have lt : levelTime A p D w m=u ᵥ* P := funext fun _ => if_neg stop
    have total : residualCost A p D w m = ∑ x,u x*d x := by
      rw [residualCost,if_neg stop,lt,←dotProduct_mulVec]
      simp only [d,mul_sub,Finset.sum_sub_distrib,dotProduct,Finset.mul_sum,u,L]
      congr 1; apply Finset.sum_congr rfl; intro x _; ring
    rw [total]; refine ⟨Finset.sum_nonneg fun x _ => nn x,?_⟩
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => nn x)]
    simp only [atLevel,if_neg stop,first_sum,first_smul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [ENNReal.ofReal_mul (show 0≤u x from hw _)]
    simp only [mul_assoc,←Finset.mul_sum]
    congr 1
    exact (row x).2

end LeanQueueingTheory.Queue.VacationBoundary
