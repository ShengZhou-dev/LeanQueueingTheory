import LeanQueueingTheory.Markov.PhaseType
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Probability.CDF

/-! # Finite mixtures of continuous phase-type distributions (theorem 7.5)
Component dimensions may differ. Choosing an initial block with probability w
gives a disjoint union of transient phases and a block-diagonal subgenerator.
-/
namespace LeanQueueingTheory.Markov.PhaseType
open Matrix NormedSpace MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal Matrix.Norms.Operator

structure Representation (I : Type*) [Fintype I] [DecidableEq I] where
  initial : I → ℝ≥0
  normalized : ∑ i, initial i = 1
  generator : Matrix I I ℝ
  off_diag : ∀ i j, i ≠ j → 0 ≤ generator i j
  row_sum : ∀ i, ∑ j, generator i j ≤ 0
  nonsingular : IsUnit generator

namespace Representation
variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*}
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

noncomputable def survival {E : Type*} [Fintype E] [DecidableEq E] (R : Representation E) (t : ℝ) :=
  ∑ i, (R.initial i : ℝ) * (∑ j, exp (t • R.generator) i j)

omit [∀ j, DecidableEq (I j)] in
private theorem row_block (G : ∀ j, Matrix (I j) (I j) ℝ) (j : J) (i : I j) :
    (∑ z, blockDiagonal' G ⟨j,i⟩ z) = ∑ k, G j i k := by
  rw [←Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ h
    simp [blockDiagonal'_apply_ne G _ _ h.symm]
  · simp

noncomputable def mixture (w : J → ℝ≥0) (hw : ∑ j, w j = 1) (R : ∀ j, Representation (I j)) :
    Representation (Sigma I) where
  initial z := w z.1 * (R z.1).initial z.2
  normalized := by
    rw [←Finset.univ_sigma_univ,Finset.sum_sigma]
    calc
      _ = ∑ j, w j := Finset.sum_congr rfl (fun j _ => by
        change (∑ s, w j * (R j).initial s) = w j
        rw [←Finset.mul_sum, (R j).normalized,mul_one])
      _ = 1 := hw
  generator := blockDiagonal' (fun j => (R j).generator)
  off_diag := by
    rintro ⟨j,i⟩ ⟨k,l⟩ h
    by_cases hj : j = k
    · subst k
      rw [blockDiagonal'_apply_eq]
      exact (R j).off_diag _ _ (fun he => h (by cases he; rfl))
    · rw [blockDiagonal'_apply_ne _ _ _ hj]
  row_sum := by rintro ⟨j,i⟩; rw [row_block]; exact (R j).row_sum i
  nonsingular := (Pi.isUnit_iff.mpr (fun j => (R j).nonsingular)).map (blockDiagonal'RingHom I ℝ)

theorem survival_mixture (w : J → ℝ≥0) (hw : ∑ j, w j = 1) (R : ∀ j, Representation (I j)) (t : ℝ) :
    (mixture w hw R).survival t = ∑ j, (w j : ℝ) * (R j).survival t := by
  simp only [survival,mixture,←blockDiagonal'_smul, exp_blockDiagonal']
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  simp only [row_block,NNReal.coe_mul,mul_assoc,Finset.mul_sum]
  have H : exp (t • (fun k => (R k).generator)) j = exp (t • (R j).generator) :=
    Pi.coe_exp (t • (fun k => (R k).generator)) j
  rw [H]

noncomputable def mixtureLaw (w : J → ℝ≥0) (μ : J → Measure ℝ) := ∑ j, (w j : ℝ≥0∞) • μ j

omit [DecidableEq J] in
theorem mixture_probability (w : J → ℝ≥0) (hw : ∑ j, w j = 1)
    (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] : IsProbabilityMeasure (mixtureLaw w μ) := by
  constructor
  simp [mixtureLaw,Measure.finsetSum_apply,←ENNReal.ofNNReal_finsetSum,hw]

theorem mixture_cdf (w : J → ℝ≥0) (hw : ∑ j, w j = 1) (R : ∀ j, Representation (I j))
    (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hμ : ∀ j t, 0 ≤ t → cdf (μ j) t = 1 - (R j).survival t) {t : ℝ} (ht : 0 ≤ t) :
    cdf (mixtureLaw w μ) t = 1 - (mixture w hw R).survival t := by
  let := mixture_probability w hw μ
  rw [cdf_eq_real,mixtureLaw,measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum]
  · rw [survival_mixture]
    have term (j : J) : (((w j : ℝ≥0∞) • μ j) (Iic t)).toReal = (w j : ℝ) * (1 - (R j).survival t) := by
      rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal,←hμ j t ht,cdf_eq_real]
      rfl
    simp_rw [term,mul_sub,mul_one,Finset.sum_sub_distrib]
    congr 1
    exact_mod_cast hw
  · exact fun j _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)

end Representation
end LeanQueueingTheory.Markov.PhaseType
