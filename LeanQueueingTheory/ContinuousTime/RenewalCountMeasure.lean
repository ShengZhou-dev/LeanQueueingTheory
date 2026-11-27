import LeanQueueingTheory.ContinuousTime.RenewalIntensity
import LeanQueueingTheory.ContinuousTime.RenewalShortWindow

/-! # Ordered pairs of renewal epochs

The law of the initial delay is kept separate from the common subsequent gap
law. Counting pairs, including repeated indices, expresses the second count
moment through a second convolution with the ordinary renewal measure.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal

theorem sum_conv (m : ℕ → Measure ℝ) (ν : Measure ℝ) [SFinite ν] :
    Measure.sum m ∗ ν = Measure.sum (fun n => m n ∗ ν) := by
  simp only [Measure.conv, Measure.prod_sum_left, Measure.map_sum (measurable_add (M := ℝ)).aemeasurable]

theorem epochWithOrigin_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : ℕ) :
    epochWithOrigin μ (i+j) = epochWithOrigin μ i ∗ epochWithOrigin μ j := by
  induction j with
  | zero => exact (Measure.conv_dirac_zero (epochWithOrigin μ i)).symm
  | succ j ih =>
    rw [Nat.add_succ, epochWithOrigin_succ, ih, Measure.conv_assoc, ← epochWithOrigin_succ]

private theorem sum_over_totals (f : ℕ → ℝ≥0∞) :
    (∑' z : ℕ × ℕ, f (z.1+z.2)) = ∑' n, ((n+1 : ℕ) : ℝ≥0∞) * f n := by
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
    (fun z : ℕ × ℕ => f (z.1+z.2)), ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  have h (x : ↥(Finset.antidiagonal n)) : x.val.1 + x.val.2 = n := Finset.mem_antidiagonal.mp x.2
  change (∑' x : ↥(Finset.antidiagonal n), f (x.val.1+x.val.2)) = _
  simp [h, tsum_fintype, nsmul_eq_mul]

theorem ordered_pair_measure (ν μ : Measure ℝ) [SFinite ν] [IsProbabilityMeasure μ]
    {A : Set ℝ} (hA : MeasurableSet A) :
    ((ν ∗ visits μ) ∗ visits μ) A =
      ∑' n, ((n+1 : ℕ) : ℝ≥0∞) * (ν ∗ epochWithOrigin μ n) A := by
  have right (m : Measure ℝ) : m ∗ visits μ =
      Measure.sum (fun n => m ∗ epochWithOrigin μ n) := by
    simp only [visits, Measure.conv, Measure.prod_sum_right, Measure.map_sum (measurable_add (M := ℝ)).aemeasurable]
  rw [right ν, sum_conv, Measure.sum_apply _ hA, ← sum_over_totals, ENNReal.tsum_prod']
  apply tsum_congr
  intro i
  rw [right _, Measure.sum_apply _ hA]
  exact tsum_congr fun j => by rw [Measure.conv_assoc, ← epochWithOrigin_add]

namespace DelayedStream
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν μ : Measure ℝ}
variable (S : DelayedStream P ν μ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem epoch_law (n : ℕ) : HasLaw (fun ω => (S.epochs ω).time n) (ν ∗ epochWithOrigin μ n) P := by
  apply HasLaw.congr _ (S.cumulative n)
  induction n with
  | zero => simpa [epochWithOrigin] using S.first
  | succ n ih =>
    have hi := S.independent.indepFun_finsetSum_of_notMem₀
      (fun i => (S.measurable_gap i).aemeasurable) (Finset.notMem_range_self (n := n+1))
    have he : (∑ i ∈ Finset.range (n+1), S.gap i) =
        (fun ω => ∑ i ∈ Finset.range (n+1), S.gap i ω) := by ext; simp
    rw [he] at hi
    rw [epochWithOrigin_succ, ← Measure.conv_assoc]
    simpa only [Finset.sum_range_succ (f := fun i => S.gap i _) (n+1)] using
      hi.hasLaw_fun_add ih (S.later n)

theorem count_power_measure {k : ℕ} (hk : 0 < k) (t : ℝ) :
    (∫⁻ ω, ((S.epochs ω).count t : ℝ≥0∞)^k ∂P) =
      ∑' n, (momentJump k n : ℝ≥0∞) * (ν ∗ epochWithOrigin μ n) (Iic t) := by
  let E := fun n => {ω | (S.epochs ω).time n ≤ t}
  have meas (n) : MeasurableSet (E n) := measurableSet_le (S.measurable_epochs n) measurable_const
  have eq (n ω) : (Ici ((S.epochs ω).time n)).indicator (fun _ => (momentJump k n : ℝ≥0∞)) t =
      (E n).indicator (fun _ => (momentJump k n : ℝ≥0∞)) ω := by
    simp [E, indicator_apply]
  simp_rw [count_telescope _ _ hk, eq]
  rw [lintegral_tsum (fun n => (measurable_const.indicator (meas n)).aemeasurable)]
  apply tsum_congr
  intro n
  rw [lintegral_indicator_const (meas n)]
  exact congrArg (_ * ·) ((S.epoch_law n).measure_eq (p := fun x => x ≤ t) measurableSet_Iic)

theorem count_mean_measure (t : ℝ) :
    (∫⁻ ω, ((S.epochs ω).count t : ℝ≥0∞) ∂P) = (ν ∗ visits μ) (Iic t) := by
  have eq := S.count_power_measure (k := 1) (by decide) t
  rw [Measure.conv_comm ν, visits, sum_conv, Measure.sum_apply _ measurableSet_Iic]
  simpa [momentJump, Measure.conv_comm ν] using eq

theorem count_second_measure (t : ℝ) :
    (∫⁻ ω, ((S.epochs ω).count t : ℝ≥0∞)^2 ∂P) + (ν ∗ visits μ) (Iic t) =
      2 * ((ν ∗ visits μ) ∗ visits μ) (Iic t) := by
  have first := S.count_power_measure (by decide : 0 < 1) t
  simp only [pow_one] at first
  rw [← S.count_mean_measure, first, S.count_power_measure (by decide : 0 < 2),
    ← ENNReal.tsum_add, ordered_pair_measure ν μ measurableSet_Iic, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← add_mul, ← mul_assoc]
  congr 1
  exact_mod_cast (show momentJump 2 n + momentJump 1 n = 2 * (n+1) by
    simp [momentJump, Nat.pow_succ, Nat.add_mul, Nat.mul_add]; omega)

end DelayedStream
end LeanQueueingTheory.ContinuousTime.Renewal
