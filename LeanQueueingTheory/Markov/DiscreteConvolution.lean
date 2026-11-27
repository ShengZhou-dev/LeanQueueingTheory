import LeanQueueingTheory.Markov.DiscretePH
import LeanQueueingTheory.Probability.PGFUniqueness
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Independence.Integrable

/-! # Convolution of two discrete PH absorption times

Initial absorption in the first chain starts the second chain immediately.
If the second chain can absorb at zero, an exit from the first chain can
also be the very last step.
-/
namespace LeanQueueingTheory.Markov.DiscretePH
open Matrix MeasureTheory ProbabilityTheory Set
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (D : DiscretePH I) (E : DiscretePH J)

noncomputable def concat : DiscretePH (I ⊕ J) where
  initial := Sum.elim D.initial (fun j => D.atom * E.initial j)
  initial_nonneg := by
    rintro (i|j)
    · exact D.initial_nonneg i
    · exact mul_nonneg D.atom_nonneg (E.initial_nonneg j)
  subprob := by
    rw [Fintype.sum_sum_type]
    change (∑ i, D.initial i) + (∑ j, D.atom*E.initial j) ≤ 1
    rw [← Finset.mul_sum]
    have := mul_le_of_le_one_right D.atom_nonneg E.subprob
    unfold atom at *; linarith
  step := fromBlocks D.step (fun i j => D.exit i * E.initial j) 0 E.step
  nonneg := by
    rintro (i|i) (j|j)
    · exact D.nonneg i j
    · exact mul_nonneg (D.exit_nonneg i) (E.initial_nonneg j)
    · exact le_rfl
    · exact E.nonneg i j
  row_le := by
    rintro (i|j)
    · rw [Fintype.sum_sum_type]
      change (∑ k, D.step i k) + (∑ l, D.exit i * E.initial l) ≤ 1
      rw [← Finset.mul_sum]
      have := mul_le_of_le_one_right (D.exit_nonneg i) E.subprob
      unfold exit at this ⊢; linarith
    · rw [Fintype.sum_sum_type]
      change (∑ _ : I, (0:ℝ)) + ∑ k, E.step j k ≤ 1
      simpa using E.row_le j
  proper := by
    let B : Matrix I J ℝ := fun i j => D.exit i * E.initial j
    change IsUnit (1-fromBlocks D.step B 0 E.step)
    have he : 1-fromBlocks D.step B 0 E.step = fromBlocks (1-D.step) (-B) 0 (1-E.step) := by
      rw [←fromBlocks_one]
      ext (i|i) (j|j) <;> simp [Matrix.fromBlocks,Matrix.of_apply]
    rw [he]
    exact isUnit_fromBlocks_zero₂₁.mpr ⟨D.proper,E.proper⟩

theorem concat_exit : (D.concat E).exit = Sum.elim (fun i => D.exit i * E.atom) E.exit := by
  funext p
  cases p with
  | inl i =>
    change 1 - ∑ k, (D.concat E).step (.inl i) k = D.exit i * E.atom
    rw [Fintype.sum_sum_type]
    change 1-((∑ k, D.step i k) + ∑ l, D.exit i*E.initial l) = _
    rw [← Finset.mul_sum]; unfold atom exit; ring
  | inr j =>
    change 1 - ∑ k, (D.concat E).step (.inr j) k = E.exit j
    rw [Fintype.sum_sum_type]
    change 1-((∑ _ : I, (0:ℝ)) + ∑ l, E.step j l) = _
    simp [exit]

theorem concat_atom : (D.concat E).atom = D.atom * E.atom := by
  simp only [atom,concat,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum]
  ring

theorem unique_continuation {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) {v : I → ℝ}
    (hv : ∀ i, v i = D.exit i + z*(D.step *ᵥ v) i) : v = D.continuation z := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr (D.scaled_unit hz)
  rw [sub_mulVec,sub_mulVec,one_mulVec,one_mulVec,smul_mulVec,smul_mulVec]
  ext i
  change v i - z * _ = D.continuation z i - z * _
  linarith [hv i,D.continuation_eq hz i]

theorem concat_pgf {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (∫ k, z^k ∂(D.concat E).pmf.toMeasure) = (∫ k, z^k ∂D.pmf.toMeasure) * ∫ k, z^k ∂E.pmf.toMeasure := by
  let x := D.continuation z
  let y := E.continuation z
  let g := E.atom + z*(E.initial ⬝ᵥ y)
  let v := Sum.elim (fun i => x i*g) y
  have hv : v = (D.concat E).continuation z := by
    apply unique_continuation _ hz
    rintro (i|j)
    · rw [D.concat_exit]
      change x i*g = D.exit i*E.atom + z * ∑ k, (D.concat E).step (.inl i) k*v k
      rw [Fintype.sum_sum_type]
      change x i*g = _ + z*((∑ k, D.step i k * (x k*g)) + ∑ l, (D.exit i*E.initial l)*y l)
      simp only [← mul_assoc (D.step i _),← Finset.sum_mul,mul_assoc (D.exit i),← Finset.mul_sum]
      have he := D.continuation_eq hz i
      change x i = D.exit i+z*(∑ k, D.step i k*x k) at he
      rw [he]
      dsimp only [g,dotProduct]
      ring
    · rw [D.concat_exit]
      change y j = E.exit j+z*∑ k, (D.concat E).step (.inr j) k*v k
      rw [Fintype.sum_sum_type]
      change y j = E.exit j+z*((∑ k : I, 0*(x k*g)) + ∑ l, E.step j l*y l)
      simpa [mulVec,dotProduct,y] using E.continuation_eq hz j
  rw [(D.concat E).pgf hz,D.pgf hz,E.pgf hz,D.concat_atom,← hv]
  simp only [dotProduct,concat,Fintype.sum_sum_type,v,Sum.elim_inl,Sum.elim_inr,
    ← mul_assoc (D.initial _),← Finset.sum_mul,mul_assoc D.atom,← Finset.mul_sum]
  dsimp only [g,x,y,dotProduct]
  ring

theorem convolution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ} (hx : Measurable X) (hy : Measurable Y) (ind : IndepFun X Y P)
    (lx : HasLaw X D.pmf.toMeasure P) (ly : HasLaw Y E.pmf.toMeasure P) :
    HasLaw (fun ω => X ω+Y ω) (D.concat E).pmf.toMeasure P := by
  have hm : Measurable (fun ω => X ω+Y ω) := hx.add hy
  let := Measure.isProbabilityMeasure_map (μ := P) hm.aemeasurable
  refine ⟨hm.aemeasurable,Probability.pgf_ext (fun z hz => ?_)⟩
  rw [integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable,D.concat_pgf E hz]
  simp only [pow_add]
  have mz := measurable_of_countable (fun k : ℕ => z^k)
  have ii := ind.comp mz mz
  rw [show (∫ a, z^(X a)*z^(Y a) ∂P) = _ from ii.integral_mul_eq_mul_integral
    (mz.comp hx).aestronglyMeasurable (mz.comp hy).aestronglyMeasurable,
    lx.integral_comp (f := fun k => z^k) mz.aestronglyMeasurable,
    ly.integral_comp (f := fun k => z^k) mz.aestronglyMeasurable]

end LeanQueueingTheory.Markov.DiscretePH
