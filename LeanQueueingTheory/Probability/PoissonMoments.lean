import LeanQueueingTheory.Probability.Poisson
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# First and second moments of Poisson counts

Course equation (2.2.35), with explicit first- and second-moment integrability.
The parameter is the expected count; zero rate and zero duration are included.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanQueueingTheory.Probability.Poisson
theorem mass_succ (r : ℝ≥0) (n : ℕ) :
    (n + 1 : ℝ) * (Real.exp (-r) * (r : ℝ) ^ (n + 1) / (n + 1).factorial) =
      r * (Real.exp (-r) * (r : ℝ) ^ n / n.factorial) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp

theorem hasSum_firstMoment (r : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ) * (Real.exp (-r) * (r : ℝ)^n / n.factorial)) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  convert! (hasSum_one_poissonMeasure r).mul_left (r : ℝ) using 1
  · ext n
    simpa only [Nat.cast_add, Nat.cast_one] using mass_succ r n
  · simp

theorem integrable_count (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa [mul_comm] using (hasSum_firstMoment r).summable

theorem mean (r : ℝ≥0) : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = r := by
  rw [integral_poissonMeasure]
  simpa [smul_eq_mul, mul_comm] using (hasSum_firstMoment r).tsum_eq

private theorem square_mass_succ (r : ℝ≥0) (n : ℕ) :
    (n + 1 : ℝ)^2 * (Real.exp (-r) * (r : ℝ) ^ (n + 1) / (n + 1).factorial) =
      r * ((n : ℝ) * (Real.exp (-r) * (r : ℝ)^n / n.factorial)) +
      r * (Real.exp (-r) * (r : ℝ)^n / n.factorial) := by
  calc
    _ = (n + 1) * ((n + 1) * (Real.exp (-r) * (r : ℝ) ^ (n + 1) /
      (n + 1).factorial)) := by ring
    _ = _ := by rw [mass_succ]; ring

theorem hasSum_secondMoment (r : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ)^2 * (Real.exp (-r) * (r : ℝ)^n / n.factorial))
      ((r : ℝ)^2 + r) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, sub_zero]
  convert! ((hasSum_firstMoment r).mul_left (r : ℝ)).add
    ((hasSum_one_poissonMeasure r).mul_left (r : ℝ)) using 1
  · ext n
    simpa only [Nat.cast_add, Nat.cast_one] using square_mass_succ r n
  · ring

theorem integrable_count_sq (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)^2) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa [mul_comm] using (hasSum_secondMoment r).summable

theorem secondMoment (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ)^2 ∂poissonMeasure r = (r : ℝ)^2 + r := by
  rw [integral_poissonMeasure]
  simpa [smul_eq_mul, mul_comm] using (hasSum_secondMoment r).tsum_eq

theorem variance_count (r : ℝ≥0) :
    variance (fun n : ℕ => (n : ℝ)) (poissonMeasure r) = r := by
  have hm : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      (integrable_count_sq r)
  rw [variance_eq_sub hm]
  change (∫ n : ℕ, (n : ℝ)^2 ∂poissonMeasure r) -
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r)^2 = r
  rw [secondMoment, mean]
  ring
/-- Mean count over an observation duration. -/
theorem mean_countLaw (rate duration : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂countLaw rate duration = (rate : ℝ) * duration :=
  mean (rate * duration)

/-- Variance of the count over an observation duration. -/
theorem variance_countLaw (rate duration : ℝ≥0) :
    variance (fun n : ℕ => (n : ℝ)) (countLaw rate duration) = (rate : ℝ) * duration :=
  variance_count (rate * duration)

end LeanQueueingTheory.Probability.Poisson
