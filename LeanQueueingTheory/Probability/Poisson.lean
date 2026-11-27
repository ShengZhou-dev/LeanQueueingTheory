import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.NormNum

/-!
# Poisson count laws: course definition 2.11 and the marginal part of theorem 2.1

The Poisson parameter is the expected count: rate times duration. Independent
Bernoulli trials over a fixed finite set are not asserted to be Poisson here.
Finite superposition is proved for random variables with actual `HasLaw` and
joint independence hypotheses. This file alone does not construct point-process
paths, independent increments or thinning (course theorem 2.2).
-/
namespace LeanQueueingTheory.Probability.Poisson

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- Count distribution over a nonnegative observation duration. -/
noncomputable def countLaw (rate duration : ℝ≥0) : Measure ℕ :=
  poissonMeasure (rate * duration)

instance (rate duration : ℝ≥0) : IsProbabilityMeasure (countLaw rate duration) :=
  inferInstanceAs (IsProbabilityMeasure (poissonMeasure (rate * duration)))

theorem countLaw_singleton (rate duration : ℝ≥0) (n : ℕ) :
    (countLaw rate duration).real {n} =
      Real.exp (-((rate : ℝ) * duration)) * ((rate : ℝ) * duration) ^ n / n.factorial := by
  exact poissonMeasure_real_singleton (rate * duration) n

theorem no_arrivals (rate duration : ℝ≥0) :
    (countLaw rate duration).real {0} = Real.exp (-((rate : ℝ) * duration)) := by
  simp [countLaw_singleton]

theorem measure_zero : poissonMeasure 0 = Measure.dirac (0 : ℕ) := by
  apply Measure.ext_of_singleton
  intro n
  rw [poissonMeasure_singleton]
  cases n <;> simp

theorem countLaw_zero_duration (rate : ℝ≥0) : countLaw rate 0 = Measure.dirac 0 := by
  simp [countLaw, measure_zero]

theorem countLaw_zero_rate (duration : ℝ≥0) : countLaw 0 duration = Measure.dirac 0 := by
  simp [countLaw, measure_zero]

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent finite sums of Poisson counts have the sum of their parameters. -/
theorem hasLaw_finset_sum [IsProbabilityMeasure P]
    (s : Finset ι) (X : ι → Ω → ℕ) (parameter : ι → ℝ≥0)
    (hind : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure (parameter i)) P) :
    HasLaw (∑ i ∈ s, X i) (poissonMeasure (∑ i ∈ s, parameter i)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, measure_zero]
      refine ⟨measurable_const.aemeasurable, ?_⟩
      change P.map (fun _ => (0 : ℕ)) = Measure.dirac 0
      simp
  | @insert i s hi ih =>
      have h := (hind.indepFun_finsetSum_of_notMem hmeas hi).symm.hasLaw_add_poissonMeasure
        (hlaw i) ih
      simpa only [Finset.sum_insert hi] using h

/-- Textbook rate parametrization of finite superposition at a fixed horizon. -/
theorem superposition_counts [IsProbabilityMeasure P]
    (s : Finset ι) (X : ι → Ω → ℕ) (rate : ι → ℝ≥0) (duration : ℝ≥0)
    (hind : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hlaw : ∀ i, HasLaw (X i) (countLaw (rate i) duration) P) :
    HasLaw (fun ω => ∑ i ∈ s, X i ω) (countLaw (∑ i ∈ s, rate i) duration) P := by
  have h := hasLaw_finset_sum s X (fun i => rate i * duration) hind hmeas hlaw
  rw [show (∑ i ∈ s, X i) = (fun ω => ∑ i ∈ s, X i ω) by ext ω; simp] at h
  simpa only [countLaw, Finset.sum_mul] using h

end LeanQueueingTheory.Probability.Poisson
