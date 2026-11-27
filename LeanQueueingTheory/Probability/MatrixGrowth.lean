import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Exponential growth of a nonnegative finite matrix observed with positive weights

The infinity operator norm is the largest row sum. A positive initial law
bounds its weighted row sum on both sides by fixed multiples of this norm.
Gelfand's formula then gives the spectral radius without imposing aperiodicity.
-/
namespace LeanQueueingTheory.Probability.MatrixGrowth
open Matrix Finset Filter
open scoped Topology Matrix.Norms.Operator NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

noncomputable def radius (A : Matrix I I ℝ) := (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal
noncomputable def weighted (p : I → ℝ) (A : Matrix I I ℝ) := ∑ i, p i * ∑ j, A i j

omit [DecidableEq I] [Nonempty I] in
private theorem row_norm (A : Matrix I I ℝ) (hA : ∀ i j, 0 ≤ A i j) (i : I) :
    ((∑ j, ‖(A.map Complex.ofRealHom) i j‖₊ : ℝ≥0) : ℝ) = ∑ j, A i j := by
  simp [Matrix.map_apply,NNReal.coe_sum,Real.norm_eq_abs,abs_of_nonneg,hA]

theorem norm_bounds (A : Matrix I I ℝ) (hA : ∀ i j, 0 ≤ A i j) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) {c : ℝ} (hc : ∀ i, c ≤ p i) :
    c * ‖A.map Complex.ofRealHom‖ ≤ weighted p A ∧ weighted p A ≤ ‖A.map Complex.ofRealHom‖ := by
  rw [Matrix.linfty_opNorm_def]
  let row := fun i : I => ∑ j, ‖(A.map Complex.ofRealHom) i j‖₊
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty row
  constructor
  · change c * ((Finset.univ.sup row : ℝ≥0) : ℝ) ≤ _
    rw [hi]
    calc
      _ = c * ∑ j, A i j := by rw [← row_norm A hA i]
      _ ≤ p i * ∑ j, A i j := mul_le_mul_of_nonneg_right (hc i) (sum_nonneg fun k _ => hA i k)
      _ ≤ _ := single_le_sum (fun k _ => mul_nonneg (hp k) (sum_nonneg fun j _ => hA k j)) (mem_univ i)
  · calc
      weighted p A ≤ ∑ i, p i * ((Finset.univ.sup row : ℝ≥0) : ℝ) := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i)
        rw [← row_norm A hA i]
        exact_mod_cast (Finset.le_sup (f := row) (mem_univ i))
      _ = _ := by rw [←sum_mul,hn,one_mul]

private theorem root_norm (A : Matrix I I ℝ) :
    Tendsto (fun n : ℕ => ‖(A.map Complex.ofRealHom)^n‖^(1/(n:ℝ))) atTop (𝓝 (radius A)) := by
  have hf : spectralRadius ℂ (A.map Complex.ofRealHom) ≠ ⊤ :=
    (lt_of_le_of_lt (spectrum.spectralRadius_le_nnnorm _) ENNReal.coe_lt_top).ne
  have hh := (ENNReal.continuousAt_toReal hf).tendsto.comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (A.map Complex.ofRealHom))
  simpa [radius,Function.comp_def, Real.rpow_nonneg (norm_nonneg _) _] using hh

theorem weighted_root (A : Matrix I I ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) :
    Tendsto (fun n : ℕ => (weighted p (A^n))^(1/(n:ℝ))) atTop (𝓝 (radius A)) := by
  let c := Finset.univ.inf' Finset.univ_nonempty p
  have hc : 0<c := (Finset.lt_inf'_iff _).mpr fun i _ => hp i
  have hconst : Tendsto (fun n : ℕ => c^(1/(n:ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow (a := c) (b := (0:ℝ)) hc.ne').tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hN := root_norm A
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hconst.mul hN) hN
  all_goals
    intro n
    have nn := Matrix.pow_apply_nonneg hA n
    have hh := norm_bounds (c := c) (A^n) nn p (fun i => (hp i).le) hn
      (fun i => univ.inf'_le p (mem_univ i))
    rw [Matrix.map_pow] at hh
  · simp only [one_div]
    rw [←Real.mul_rpow hc.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (mul_nonneg hc.le (norm_nonneg _)) hh.1 (by positivity)
  · exact Real.rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hp i).le (sum_nonneg fun j _ => nn i j))
      hh.2 (by positivity)

end LeanQueueingTheory.Probability.MatrixGrowth
