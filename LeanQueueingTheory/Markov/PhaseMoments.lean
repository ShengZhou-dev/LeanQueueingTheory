import LeanQueueingTheory.Markov.PhaseRenewal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Matrix integrals for phase-type moments and transforms (§7.1.4)
The same identity applies to T and to the shifted generator T - sI.
Decay and integrability describe transience of the weighted semigroup.
-/
namespace LeanQueueingTheory.Markov.PhaseType
open MeasureTheory Filter Set NormedSpace
open scoped Topology Matrix.Norms.Operator
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

noncomputable def weighted (G : A) (k : ℕ) (t : ℝ) := t^k • exp (t • G)
noncomputable def kernelMoment (G : A) (k : ℕ) := ∫ t in Ioi (0:ℝ), weighted G k t

set_option backward.isDefEq.respectTransparency false in
private theorem weighted_deriv (G : A) (k : ℕ) (t : ℝ) :
    HasDerivAt (weighted G k) (weighted G k t * G + (k:ℝ) • weighted G (k-1) t) t := by
  unfold weighted
  simpa only [Algebra.smul_mul_assoc, smul_smul] using
    (hasDerivAt_pow k t).fun_smul (hasDerivAt_exp_smul_const (𝕂 := ℝ) G t)

theorem moment_balance (G : A) (k : ℕ)
    (hi : IntegrableOn (weighted G k) (Ioi 0))
    (hp : IntegrableOn (weighted G (k-1)) (Ioi 0))
    (decay : Tendsto (weighted G k) atTop (𝓝 0)) :
    kernelMoment G k * (-G) = (k:ℝ) • kernelMoment G (k-1) + weighted G k 0 := by
  let L := (ContinuousLinearMap.mul ℝ A).flip G
  have di : IntegrableOn (fun t => weighted G k t * G) (Ioi 0) := L.integrable_comp hi
  have dp : IntegrableOn (fun t => (k:ℝ) • weighted G (k-1) t) (Ioi 0) := Integrable.smul (k:ℝ) hp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun t _ => weighted_deriv G k t) (di.add dp) decay
  rw [integral_add di dp,integral_smul] at h
  have he := L.integral_comp_comm hi
  change (∫ t in Ioi (0:ℝ), weighted G k t * G) = kernelMoment G k * G at he
  rw [he,zero_sub] at h
  change _ + (k:ℝ) • kernelMoment G (k-1) = -weighted G k 0 at h
  rw [mul_neg]
  calc
    _ = -((kernelMoment G k * G + (k:ℝ) • kernelMoment G (k-1)) - (k:ℝ) • kernelMoment G (k-1)) := by abel
    _ = _ := by rw [h]; abel

/-- Resolvent and every higher integrated power, with U the right inverse
of the negative (possibly Laplace-shifted) generator. -/
theorem moment_formula (G U : A) (inv : (-G)*U = 1)
    (hi : ∀ k, IntegrableOn (weighted G k) (Ioi 0))
    (decay : ∀ k, Tendsto (weighted G k) atTop (𝓝 0)) (k : ℕ) :
    kernelMoment G k = (k.factorial : ℝ) • U^(k+1) := by
  have step (n : ℕ) : kernelMoment G n * (-G) * U =
      ((n : ℝ) • kernelMoment G (n-1) + weighted G n 0)*U :=
    congrArg (· * U) (moment_balance G n (hi n) (hi _) (decay n))
  induction k with
  | zero =>
    have eq := step 0
    rw [mul_assoc,inv,mul_one] at eq
    simpa [weighted] using eq
  | succ k ih =>
    have h := step (k+1)
    simp only [mul_assoc,inv,mul_one,Nat.add_sub_cancel,weighted,zero_pow (Nat.succ_ne_zero k),
      zero_smul,add_zero] at h
    rw [h,ih,Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,smul_smul,
      ←pow_succ,Nat.factorial_succ,Nat.cast_mul]

end LeanQueueingTheory.Markov.PhaseType
