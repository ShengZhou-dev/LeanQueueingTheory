import LeanQueueingTheory.Queue.EmptyVacation

/-! # Missing overflow mass in (7.6.63) and the terminal zero in (7.6.114) -/
namespace LeanQueueingTheory.Queue.VacationFullExample
open Real Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

/-- Single vacation, capacity one, all event rates one. Modes are closing,
empty and loaded vacation, standby, setup, and busy. -/
def generator : Matrix (Fin 6) (Fin 6) ℚ := !![
  -2,1,0,0,0,1;
  0,-2,1,1,0,0;
  0,0,-1,0,1,0;
  0,0,0,-1,1,0;
  0,0,0,0,-1,1;
  1,0,0,0,0,-1]

def mass : Fin 6 → ℚ := ![2/11,1/11,1/11,1/11,2/11,4/11]

theorem equilibrium : (∀ i,0≤mass i) ∧ (∑ i,mass i)=1 ∧ mass ᵥ* generator=0 := by
  refine ⟨fun i => ?_,?_,?_⟩
  · fin_cases i <;> norm_num [mass]
  · norm_num [mass,Fin.sum_univ_succ]
  · ext j; fin_cases j <;> norm_num [mass,generator,vecMul,dotProduct,Fin.sum_univ_succ]

/-- Even interpreting the free subscript i in the first sum as K, its B₀
omits batches observed during a service starting full. -/
theorem single_full_service :
    let B₀ := ∫ t : ℝ, Real.exp (-1*t) ∂expMeasure 1
    let printed := ((mass 0:ℝ)+mass 4)*B₀
    (mass 5:ℝ)=4/11 ∧ printed=2/11 ∧ (mass 5:ℝ)≠printed := by
  dsimp only; rw [EmptyVacation.vacation_lst (by norm_num : (0:ℝ)≤1)]
  have h0 : mass 0 = 2/11 := by decide +kernel
  have h4 : mass 4 = 2/11 := by decide +kernel
  have h5 : mass 5 = 4/11 := by decide +kernel
  rw [h0,h4,h5]; norm_num

theorem multiple_full_service : (EmptyVacation.mass 4:ℝ)=1/3 ∧ (EmptyVacation.mass 4:ℝ)≠0 := by
  have h : EmptyVacation.mass 4 = 1/3 := by decide +kernel
  rw [h]; norm_num

end LeanQueueingTheory.Queue.VacationFullExample
