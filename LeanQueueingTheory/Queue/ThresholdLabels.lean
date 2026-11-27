import LeanQueueingTheory.Queue.VacationExtraMean
import Mathlib.Probability.UniformOn

/-! # Uniform customer positions at a deterministic restart threshold

For the N-policy the additional count is uniform on 0,...,N-1. Computing
both raw moments of this law corrects the printed second moment (6.7.57). -/
namespace LeanQueueingTheory.Queue.ThresholdPolicy
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
variable (N : ℕ) (hN : 0<N)

theorem labels : VacationBacklog.extra (Measure.dirac N) = uniformOn (Finset.range N : Set ℕ) := by
  have hi : Integrable (fun n : ℕ => (n:ℝ)) (Measure.dirac N) := integrable_dirac (by simp)
  ext D hD
  let f := D.indicator (fun _ => (1:ℝ≥0∞))
  have h := VacationBacklog.label_lintegral (Measure.dirac N) hi f
  rw [lintegral_dirac' _ Measurable.of_discrete,integral_dirac,ENNReal.ofReal_natCast,
    show (∫⁻ k, f k ∂VacationBacklog.extra (Measure.dirac N)) = _ from
      (lintegral_indicator hD _).trans (setLIntegral_one _)] at h
  rw [h,uniformOn,ProbabilityTheory.cond,Measure.smul_apply,Measure.restrict_apply hD,smul_eq_mul,
    Measure.count_apply_finset,card_range]
  congr 1
  have eq : (∫⁻ k in (Finset.range N : Set ℕ), f k ∂Measure.count) = Measure.count (D ∩ (Finset.range N: Set ℕ)) := by
    rw [show (∫⁻ k in (Finset.range N : Set ℕ), f k ∂Measure.count) = _ from lintegral_indicator hD _,
      setLIntegral_one,Measure.restrict_apply hD]
  rw [lintegral_finset] at eq
  simpa only [Measure.count_singleton,mul_one] using eq

theorem label_integral (f : ℕ → ℝ) :
    ∫ k, f k ∂VacationBacklog.extra (Measure.dirac N) = (∑ j ∈ range N, f j)/N := by
  rw [labels,uniformOn,ProbabilityTheory.cond,integral_smul_measure,Measure.count_apply_finset,card_range,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,setIntegral_finset]
  · simp [div_eq_mul_inv,mul_comm]
  · rw [← (Finset.range N : Set ℕ).biUnion_of_singleton]
    apply (integrableOn_finite_biUnion (Finset.range N).finite_toSet).mpr
    exact fun j _ => integrableOn_singleton (by simp) (by simp)

private theorem sum_linear (n : ℕ) : (∑ k ∈ range n, (k:ℝ)) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

private theorem sum_square (n : ℕ) : (∑ k ∈ range n, (k:ℝ)^2) = (n:ℝ)*(n-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

include hN in
theorem moments :
    (∫ k : ℕ, (k:ℝ) ∂VacationBacklog.extra (Measure.dirac N)) = ((N:ℝ)-1)/2 ∧
    (∫ k : ℕ, (k:ℝ)^2 ∂VacationBacklog.extra (Measure.dirac N)) = ((N:ℝ)-1)*(2*N-1)/6 := by
  rw [label_integral,label_integral,sum_linear,sum_square]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  constructor <;> field_simp

theorem second_at_two :
    (∫ k : ℕ, (k:ℝ)^2 ∂VacationBacklog.extra (Measure.dirac 2)) = 1/2 ∧
    (∫ k : ℕ, (k:ℝ)^2 ∂VacationBacklog.extra (Measure.dirac 2)) ≠ 2*(2-1)*(2-2)/3 := by
  rw [(moments 2 (by decide)).2]
  norm_num

/-- For one arrival the threshold releases immediately. With unit-rate
exponential gaps, the independent-vacation expression from (6.7.56)
would give one instead of zero. -/
theorem mean_at_one :
    (∫ k : ℕ, (k:ℝ) ∂VacationBacklog.extra (Measure.dirac 1)) = 0 := by
  rw [(moments 1 (by decide)).1]; norm_num

end LeanQueueingTheory.Queue.ThresholdPolicy
