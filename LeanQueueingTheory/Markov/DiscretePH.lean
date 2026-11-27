import LeanQueueingTheory.Markov.SubstochasticDecay
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-! # Absorption law of a finite discrete phase-type chain

The missing mass of the initial row is absorbed at step zero. At positive
times the chain survives in the transient block and takes its exit column
on the last step. The same convergent matrix series gives total mass and
the probability generating function, including both endpoints.
-/
namespace LeanQueueingTheory.Markov

structure DiscretePH (I : Type*) [Fintype I] [DecidableEq I] where
  initial : I → ℝ
  initial_nonneg : ∀ i, 0 ≤ initial i
  subprob : ∑ i, initial i ≤ 1
  step : Matrix I I ℝ
  nonneg : ∀ i j, 0 ≤ step i j
  row_le : ∀ i, ∑ j, step i j ≤ 1
  proper : IsUnit (1-step)

namespace DiscretePH
open Matrix MeasureTheory
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (D : DiscretePH I)

noncomputable def atom := 1 - ∑ i, D.initial i
noncomputable def exit (i : I) := 1 - ∑ j, D.step i j
noncomputable def rowHit (n : ℕ) := (D.step ^ n) *ᵥ D.exit
noncomputable def mass : ℕ → ℝ
  | 0 => D.atom
  | n+1 => D.initial ⬝ᵥ D.rowHit n

theorem atom_nonneg : 0 ≤ D.atom := sub_nonneg.mpr D.subprob
theorem exit_nonneg (i : I) : 0 ≤ D.exit i := sub_nonneg.mpr (D.row_le i)
theorem rowHit_nonneg (n : ℕ) (i : I) : 0 ≤ D.rowHit n i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (Substochastic.power_nonneg _ D.nonneg n i j) (D.exit_nonneg j))
theorem mass_nonneg : ∀ n, 0 ≤ D.mass n
  | 0 => D.atom_nonneg
  | n+1 => Finset.sum_nonneg (fun i _ => mul_nonneg (D.initial_nonneg i) (D.rowHit_nonneg n i))

theorem scaled_powers {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun n : ℕ => (z • D.step)^n) := by
  have hs := Substochastic.summable_powers D.step D.nonneg D.row_le D.proper
  apply Pi.summable.mpr
  intro i
  apply Pi.summable.mpr
  intro j
  simp only [smul_pow,Matrix.smul_apply,smul_eq_mul]
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hz.1 n)
    (Substochastic.power_nonneg _ D.nonneg n i j)) (fun n => ?_) (Pi.summable.mp (Pi.summable.mp hs i) j)
  exact mul_le_of_le_one_left (Substochastic.power_nonneg _ D.nonneg n i j) (pow_le_one₀ hz.1 hz.2)

theorem scaled_unit {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : IsUnit (1-z • D.step) :=
  IsUnit.of_mul_eq_one_right _ (D.scaled_powers hz).tsum_pow_mul_one_sub

theorem series {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => (z • D.step)^n) (1-z • D.step)⁻¹ := by
  have hu := (1-z • D.step).isUnit_iff_isUnit_det.mp (D.scaled_unit hz)
  have h := congrArg (fun A : Matrix I I ℝ => A * (1-z • D.step)⁻¹) (D.scaled_powers hz).tsum_pow_mul_one_sub
  rw [mul_assoc,mul_nonsing_inv _ hu,mul_one,one_mul] at h
  exact h ▸ (D.scaled_powers hz).hasSum

noncomputable def continuation (z : ℝ) := (1-z • D.step)⁻¹ *ᵥ D.exit

theorem continuation_eq {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (i : I) :
    D.continuation z i = D.exit i + z*(D.step *ᵥ D.continuation z) i := by
  have h : (1-z • D.step) *ᵥ D.continuation z = D.exit := by
    rw [continuation,mulVec_mulVec,mul_nonsing_inv _ ((1-z • D.step).isUnit_iff_isUnit_det.mp (D.scaled_unit hz)),one_mulVec]
  rw [sub_mulVec,one_mulVec,smul_mulVec] at h
  have hh := congrFun h i
  change D.continuation z i - z*(D.step *ᵥ D.continuation z) i = D.exit i at hh
  linarith

theorem row_series {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (i : I) :
    HasSum (fun n : ℕ => z^n*D.rowHit n i) (D.continuation z i) := by
  have h (j : I) := (Pi.hasSum.mp (Pi.hasSum.mp (D.series hz) i) j).mul_right (D.exit j)
  simpa only [rowHit,continuation,mulVec,dotProduct,Finset.mul_sum,smul_pow,Matrix.smul_apply,smul_eq_mul,mul_assoc]
    using hasSum_sum (s := Finset.univ) (fun j _ => h j)

theorem exit_eq : D.exit = (1-D.step) *ᵥ (fun _ => (1:ℝ)) := by
  rw [sub_mulVec,one_mulVec]
  ext i
  simp [exit,mulVec,dotProduct]

theorem continuation_one : D.continuation 1 = fun _ => 1 := by
  rw [continuation,one_smul,D.exit_eq,mulVec_mulVec,nonsing_inv_mul _ ((1-D.step).isUnit_iff_isUnit_det.mp D.proper),one_mulVec]

theorem mass_series {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => D.mass n*z^n) (D.atom+z*(D.initial ⬝ᵥ D.continuation z)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,mul_one,mass,add_sub_cancel_left]
  have h (i : I) := ((D.row_series hz i).mul_left (D.initial i)).mul_left z
  have hs := hasSum_sum (s := Finset.univ) (fun i _ => h i)
  simp only [dotProduct,Finset.mul_sum,pow_succ,Finset.sum_mul]
  convert hs using 1 <;> try rfl
  ext n
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem normalized : HasSum D.mass 1 := by
  simpa [D.continuation_one,atom,dotProduct] using D.mass_series (z := 1) (by constructor <;> norm_num)

noncomputable def pmf : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (D.mass n), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg D.mass_nonneg D.normalized.summable,D.normalized.tsum_eq]
    simp⟩

theorem pgf {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (∫ n, z^n ∂D.pmf.toMeasure) = D.atom + z*(D.initial ⬝ᵥ D.continuation z) := by
  have hi : Integrable (fun n : ℕ => z^n) D.pmf.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    exact ae_of_all _ (fun n => by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 n)]; exact pow_le_one₀ hz.1 hz.2)
  rw [PMF.integral_eq_tsum _ _ hi]
  change (∑' n : ℕ, (ENNReal.ofReal (D.mass n)).toReal * z^n) = _
  simp_rw [ENNReal.toReal_ofReal (D.mass_nonneg _)]
  exact (D.mass_series hz).tsum_eq

end DiscretePH
end LeanQueueingTheory.Markov
