import LeanQueueingTheory.Probability.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # The empty-vacation term in two multiple-vacation transforms

One arrival phase, individual Poisson arrivals of rate one, capacity one,
and independent rate-one service, setup, shutdown and vacation durations.
A vacation ending empty starts another vacation. With unit batches both
admission rules coincide.
-/
namespace LeanQueueingTheory.Queue.EmptyVacation
open Real Set MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

/-- Phase order: shutdown, empty vacation, occupied vacation, setup, busy.
The invisible empty-vacation restart and blocked arrivals are self-events. -/
def generator : Matrix (Fin 5) (Fin 5) ℚ := !![
  -2, 1, 0, 0, 1;
   0,-1, 1, 0, 0;
   0, 0,-1, 1, 0;
   0, 0, 0,-1, 1;
   1, 0, 0, 0,-1]

def mass : Fin 5 → ℚ := ![1/6,1/6,1/6,1/6,1/3]

theorem stationary : (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧ mass ᵥ* generator = 0 := by
  refine ⟨fun i => ?_,?_,?_⟩
  · fin_cases i <;> norm_num [mass]
  · norm_num [mass,Fin.sum_univ_succ]
  · ext j; fin_cases j <;> norm_num [mass,generator,vecMul,dotProduct,Fin.sum_univ_succ]

/-- The transform of an actual exponential vacation; by memorylessness it is
also the residual transform conditional on still being on that vacation. -/
theorem vacation_lst {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫ x : ℝ, exp (-θ*x) ∂expMeasure 1) = 1/(1+θ) := by
  rw [Probability.Exponential.integral_eq (by norm_num : (0:ℝ)<1),one_mul]
  have e (x : ℝ) : exp (-θ*x)*exp (-(1*x)) = exp ((-(1+θ))*x) := by
    rw [←Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_exp_mul_Ioi (by linarith : -(1+θ)<0)]
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]

/-- At theta = 1/2 the observed empty-vacation transform is 1/9, whereas
(7.6.118) and (7.6.131) give 2/9. The completed shutdown rate is its
stationary mass times the unit shutdown rate; D0 = -1 in both policies. -/
theorem printed_empty_transform :
    let θ : ℝ := 1/2
    let V := ∫ x : ℝ, exp (-θ*x) ∂expMeasure 1
    let observed := (mass 1 : ℝ) * V
    let printed := (mass 0 : ℝ) * V * (1-θ)⁻¹
    observed = 1/9 ∧ printed = 2/9 ∧ observed ≠ printed := by
  dsimp only
  rw [vacation_lst (by norm_num)]
  norm_num [mass]

end LeanQueueingTheory.Queue.EmptyVacation
