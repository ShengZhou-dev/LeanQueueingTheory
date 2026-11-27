import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Residual-period Laplace transforms for finite Markov phases
During a period of length l the phases evolve as exp(uG). At inspection
the residual time is l-u. Integration by parts gives the common matrix
balance for vacation, setup and service periods under either admission rule.
-/
namespace LeanQueueingTheory.Queue.PeriodTransform
open MeasureTheory Set NormedSpace
open scoped Matrix.Norms.Operator
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

noncomputable def occupation (G : A) (θ l : ℝ) : A :=
  ∫ u in (0:ℝ)..l, Real.exp (θ*(u-l)) • exp (u • G)

theorem period_balance (G : A) (θ l : ℝ) :
    occupation G θ l * (θ • (1:A) + G) =
      exp (l • G) - Real.exp (-θ*l) • (1:A) := by
  let f := fun u : ℝ => Real.exp (θ*(u-l)) • exp (u • G)
  let H := θ • (1:A) + G
  have der (u : ℝ) : HasDerivAt f (f u * H) u := by
    have hs : HasDerivAt (fun x : ℝ => Real.exp (θ*(x-l))) (Real.exp (θ*(u-l))*θ) u := by
      simpa using (((hasDerivAt_id u).sub_const l).const_mul θ).exp
    have hm := hasDerivAt_exp_smul_const (𝕂 := ℝ) G u
    have hh := hs.smul hm
    convert! hh using 1
    dsimp [H,f]
    simp [mul_add,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,smul_smul,add_comm,mul_comm]
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun u => (der u).continuousAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := l)
    (fun u _ => der u) ((cf.mul continuous_const).intervalIntegrable _ _)
  let L := (ContinuousLinearMap.mul ℝ A).flip H
  have em : (∫ u in (0:ℝ)..l, L (f u)) = L (∫ u in (0:ℝ)..l, f u) :=
    L.intervalIntegral_comp_comm (cf.intervalIntegrable _ _)
  change (∫ u in (0:ℝ)..l, f u * H) = (∫ u in (0:ℝ)..l, f u) * H at em
  rw [em] at e
  simpa [f,H,occupation] using e

/-- Average over the independent distribution of the length of a period.
The identity is valid even at singular transform parameters. -/
theorem random_period (G : A) (θ : ℝ) (B : Measure ℝ) [IsProbabilityMeasure B]
    (hR : Integrable (occupation G θ) B) (hE : Integrable (fun l : ℝ => exp (l • G)) B)
    (hL : Integrable (fun l : ℝ => Real.exp (-θ*l)) B) :
    (∫ l, occupation G θ l ∂B) * (θ • (1:A) + G) =
      (∫ l : ℝ, exp (l • G) ∂B) - (∫ l, Real.exp (-θ*l) ∂B) • (1:A) := by
  let L := (ContinuousLinearMap.mul ℝ A).flip (θ • (1:A) + G)
  have e := L.integral_comp_comm hR
  change (∫ l, occupation G θ l * (θ • (1:A) + G) ∂B) = (∫ l, occupation G θ l ∂B) * (θ • (1:A) + G) at e
  rw [←e]
  simp_rw [period_balance]
  rw [integral_sub hE (hL.smul_const (1:A)),integral_smul_const]

/-- In the empty-vacation block of a multiple-vacation queue the entry
intensity includes both completed shutdowns C and empty vacation endings V.
E is the expected phase transition over a vacation with no admissions.
At a regular transform parameter U is the right inverse of -(theta I+G).
Row intensities can be represented by matrices with one populated row. -/
theorem multiple_empty (G : A) (θ : ℝ) (B : Measure ℝ) [IsProbabilityMeasure B]
    (hR : Integrable (occupation G θ) B) (hE : Integrable (fun l : ℝ => exp (l • G)) B)
    (hL : Integrable (fun l : ℝ => Real.exp (-θ*l)) B) (C V U : A)
    (emptyStep : (C+V)*(∫ l : ℝ, exp (l • G) ∂B) = V)
    (regular : (-(θ • (1:A) + G))*U = 1) :
    (C+V)*(∫ l, occupation G θ l ∂B) =
      ((C+V)*((∫ l, Real.exp (-θ*l) ∂B) • (1:A)) - V)*U := by
  have e := congrArg (fun x : A => (C+V)*x) (random_period G θ B hR hE hL)
  rw [mul_sub,emptyStep,←mul_assoc] at e
  calc
    _ = ((C+V)*(∫ l, occupation G θ l ∂B))*((-(θ • (1:A)+G))*U) := by rw [regular,mul_one]
    _ = _ := by rw [←mul_assoc,mul_neg,e,neg_sub]

end LeanQueueingTheory.Queue.PeriodTransform
