import LeanQueueingTheory.ContinuousTime.RenewalCountMeasure
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Ordered triples of renewal epochs and the third count moment -/
namespace LeanQueueingTheory.ContinuousTime.Renewal

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

private theorem triangle (n : ℕ) : 2*(∑ i ∈ Finset.range (n+1), (i+1 : ℕ)) = (n+1)*(n+2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private theorem triangle_sum (f : ℕ → ℝ≥0∞) :
    2*(∑' z : ℕ × ℕ, ((z.1+1 : ℕ) : ℝ≥0∞)*f (z.1+z.2)) =
      ∑' n : ℕ, (((n+1)*(n+2) : ℕ) : ℝ≥0∞)*f n := by
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
    (fun z : ℕ × ℕ => ((z.1+1 : ℕ) : ℝ≥0∞)*f (z.1+z.2)), ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  change 2*(∑' z : ↥(Finset.antidiagonal n), ((z.val.1+1 : ℕ) : ℝ≥0∞)*f (z.val.1+z.val.2)) = _
  have eq (z : ↥(Finset.antidiagonal n)) : z.val.1+z.val.2=n := Finset.mem_antidiagonal.mp z.2
  simp_rw [eq, tsum_fintype, ← Finset.sum_mul, ← mul_assoc]
  congr 1
  norm_cast
  rw [Finset.sum_coe_sort (Finset.antidiagonal n) (fun z => z.1+1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => i+1)]
  exact triangle n

theorem ordered_triple_measure (ν μ : Measure ℝ) [SFinite ν] [IsProbabilityMeasure μ]
    {A : Set ℝ} (hA : MeasurableSet A) :
    2*(((ν ∗ visits μ) ∗ visits μ) ∗ visits μ) A =
      ∑' n : ℕ, (((n+1)*(n+2) : ℕ) : ℝ≥0∞)*(ν ∗ epochWithOrigin μ n) A := by
  have weights : (ν ∗ visits μ) ∗ visits μ = Measure.sum
      (fun i => ((i+1 : ℕ) : ℝ≥0∞) • (ν ∗ epochWithOrigin μ i)) := by
    ext a ha
    simp only [Measure.sum_apply _ ha, Measure.smul_apply, smul_eq_mul, ordered_pair_measure ν μ ha]
  rw [weights, sum_conv, Measure.sum_apply _ hA, ← triangle_sum, ENNReal.tsum_prod']
  congr 1
  apply tsum_congr
  intro i
  rw [Measure.conv_smul_left, Measure.smul_apply, smul_eq_mul, visits, Measure.conv,
    Measure.prod_sum_right, Measure.map_sum measurable_add.aemeasurable, Measure.sum_apply _ hA,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  congr 1
  change ((ν ∗ epochWithOrigin μ i) ∗ epochWithOrigin μ j) A = _
  rw [Measure.conv_assoc, ← epochWithOrigin_add]

namespace DelayedStream
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν μ : Measure ℝ}
variable (S : DelayedStream P ν μ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem count_third_measure (t : ℝ) :
    (∫⁻ ω, ((S.epochs ω).count t : ℝ≥0∞)^3 ∂P) +
      3*(∫⁻ ω, ((S.epochs ω).count t : ℝ≥0∞)^2 ∂P) + 2*(ν ∗ visits μ) (Iic t) =
        6*(((ν ∗ visits μ) ∗ visits μ) ∗ visits μ) (Iic t) := by
  have first := S.count_power_measure (by decide : 0 < 1) t
  simp only [pow_one] at first
  rw [← S.count_mean_measure, first, S.count_power_measure (by decide : 0 < 2),
    S.count_power_measure (by decide : 0 < 3), show (6:ℝ≥0∞) = 3*2 by norm_num, mul_assoc,
    ordered_triple_measure ν μ measurableSet_Iic, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [← mul_assoc, ← add_mul, ← mul_assoc, ← add_mul, ← mul_assoc]
  congr 1
  exact_mod_cast (show momentJump 3 n + 3*momentJump 2 n + 2*momentJump 1 n = 3*((n+1)*(n+2)) by
    simp [momentJump, Nat.pow_succ, Nat.add_mul, Nat.mul_add]; omega)

end DelayedStream
end LeanQueueingTheory.ContinuousTime.Renewal
