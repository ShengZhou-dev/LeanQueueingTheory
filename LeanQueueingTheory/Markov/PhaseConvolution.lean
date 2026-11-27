import LeanQueueingTheory.Markov.PhaseRenewal
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Independence.Integrable
import Mathlib.Tactic

/-! # Concatenating two phase-type service times (Theorem 7.4)
An exit from the first block initializes the second. Its transfer equation
is solved on the lower block first and then on the upper block, yielding
the transform of a sum of independent durations.
-/
namespace LeanQueueingTheory.Markov.PhaseType.Representation
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
noncomputable def concatenate (R : Representation I) (S : Representation J) : Representation (I ⊕ J) where
  initial := Sum.elim R.initial (fun _ => 0)
  normalized := by simp [Fintype.sum_sum_type,R.normalized]
  generator := fromBlocks R.generator (fun i j => R.exitRate i * S.initial j) 0 S.generator
  off_diag := by
    rintro (i|i) (j|j) h
    · exact R.off_diag i j (by simpa using h)
    · exact mul_nonneg (R.exitRate_nonneg i) (S.initial j).coe_nonneg
    · exact le_rfl
    · exact S.off_diag i j (by simpa using h)
  row_sum := by
    have sumS : (∑ j, ((S.initial j : ℝ≥0) : ℝ)) = 1 := by exact_mod_cast S.normalized
    rintro (i|j)
    · rw [Fintype.sum_sum_type]
      change (∑ k, R.generator i k) + (∑ l, R.exitRate i * (S.initial l : ℝ)) ≤ 0
      rw [← Finset.mul_sum, sumS, mul_one]
      simp [exitRate]
    · rw [Fintype.sum_sum_type]
      change (∑ _ : I, (0 : ℝ)) + (∑ k, S.generator j k) ≤ 0
      simpa using S.row_sum j
  nonsingular := isUnit_fromBlocks_zero₂₁.mpr ⟨R.nonsingular,S.nonsingular⟩

noncomputable def transferValue {E : Type*} [Fintype E] [DecidableEq E] (R : Representation E) (q : E → ℝ) :=
  ∑ i, (R.initial i : ℝ) * q i

/-- Componentwise form of (tI-T)q = Tᵒ. -/
def Resolves {E : Type*} [Fintype E] [DecidableEq E] (R : Representation E) (t : ℝ) (q : E → ℝ) :=
  ∀ i, t*q i - ∑ j, R.generator i j*q j = R.exitRate i

theorem concatenate_exit (R : Representation I) (S : Representation J) :
    (concatenate R S).exitRate = Sum.elim (fun _ => 0) S.exitRate := by
  have h : ∑ j, ((S.initial j : ℝ≥0):ℝ) = 1 := by exact_mod_cast S.normalized
  funext x
  cases x with
  | inl i =>
    change -(∑ j, (concatenate R S).generator (.inl i) j) = 0
    rw [Fintype.sum_sum_type]
    change -((∑ k, R.generator i k) + ∑ l, R.exitRate i * (S.initial l : ℝ)) = 0
    rw [← Finset.mul_sum, h, mul_one]
    simp [exitRate]
  | inr j =>
    change -(∑ k, (concatenate R S).generator (.inr j) k) = S.exitRate j
    rw [Fintype.sum_sum_type]
    change -((∑ _ : I, (0 : ℝ)) + ∑ l, S.generator j l) = S.exitRate j
    simp [exitRate]

theorem concatenate_resolves (R : Representation I) (S : Representation J) {t : ℝ} {x : I → ℝ} {y : J → ℝ}
    (hx : R.Resolves t x) (hy : S.Resolves t y) :
    (concatenate R S).Resolves t (Sum.elim (fun i => x i * S.transferValue y) y) := by
  rintro (i|j)
  · rw [concatenate_exit, Fintype.sum_sum_type]
    change t * (x i * S.transferValue y) - ((∑ k, R.generator i k * (x k * S.transferValue y)) +
      ∑ l, (R.exitRate i * (S.initial l : ℝ)) * y l) = 0
    simp_rw [← mul_assoc (R.generator _ _), ← Finset.sum_mul,
      mul_assoc (R.exitRate _), ← Finset.mul_sum]
    change t * (x i * S.transferValue y) - ((∑ k, R.generator i k * x k) *
      S.transferValue y + R.exitRate i * S.transferValue y) = 0
    linear_combination S.transferValue y * hx i
  · rw [concatenate_exit, Fintype.sum_sum_type]
    change t * y j - ((∑ k, 0 * (x k * S.transferValue y)) +
      ∑ l, S.generator j l * y l) = S.exitRate j
    simpa using hy j

theorem concatenate_value (R : Representation I) (S : Representation J) (x : I → ℝ) (y : J → ℝ) :
    (concatenate R S).transferValue (Sum.elim (fun i => x i * S.transferValue y) y) =
      R.transferValue x * S.transferValue y := by
  simp [transferValue,concatenate,Fintype.sum_sum_type,Finset.sum_mul,mul_assoc]

/-- On any independent realization, the transfer of the block representation
agrees with the actual Laplace transform of the sum. -/
theorem sum_transform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hmX : Measurable X) (hmY : Measurable Y) (ind : IndepFun X Y P)
    (R : Representation I) (S : Representation J) {t : ℝ} {x : I → ℝ} {y : J → ℝ}
    (lx : (∫ ω, Real.exp (-t*X ω) ∂P) = R.transferValue x)
    (ly : (∫ ω, Real.exp (-t*Y ω) ∂P) = S.transferValue y) :
    (∫ ω, Real.exp (-t*(X ω+Y ω)) ∂P) =
      (concatenate R S).transferValue (Sum.elim (fun i => x i * S.transferValue y) y) := by
  rw [concatenate_value,←lx,←ly]
  simp_rw [mul_add,Real.exp_add]
  have hi : IndepFun (fun ω => Real.exp (-t*X ω)) (fun ω => Real.exp (-t*Y ω)) P :=
    ind.comp (φ := fun a : ℝ => Real.exp (-t*a)) (ψ := fun a : ℝ => Real.exp (-t*a)) (by fun_prop) (by fun_prop)
  exact hi.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop)

end LeanQueueingTheory.Markov.PhaseType.Representation
