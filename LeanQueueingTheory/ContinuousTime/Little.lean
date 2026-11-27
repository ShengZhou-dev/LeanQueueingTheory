import LeanQueueingTheory.ContinuousTime.SamplePath
import Mathlib.Topology.Algebra.Order.Field

/-!
# Long-run Little's law from actual customer lifetimes

The finite-window identity is derived in `SamplePath`, not assumed. The hypotheses
here are arrival-rate and customer-average-sojourn limits plus a negligible
right-boundary remainder. We derive existence of the time-average population limit.
This is a deterministic, initially empty, pathwise result; stationary/Palm or
almost-sure conclusions require a separate stochastic model.
-/
namespace LeanQueueingTheory.ContinuousTime.SamplePath

open Filter Topology

/-- The pathwise long-run Little theorem, with its exact boundary hypothesis. -/
theorem little (q : SamplePath) {rate mean : ℝ}
    (hRate : Tendsto q.arrivalRate atTop (𝓝 rate))
    (hMean : Tendsto q.meanSojourn atTop (𝓝 mean))
    (hBoundary : Tendsto (fun T => q.residual T / T) atTop (𝓝 0)) :
    Tendsto (fun T => q.area T / T) atTop (𝓝 (rate * mean)) := by
  have h := (hRate.mul hMean).sub hBoundary
  simpa only [sub_zero, ← q.average_identity] using h

/-- If a population average was already named, its limit is arrival rate times mean sojourn. -/
theorem little_eq (q : SamplePath) {rate mean populationMean : ℝ}
    (hRate : Tendsto q.arrivalRate atTop (𝓝 rate))
    (hMean : Tendsto q.meanSojourn atTop (𝓝 mean))
    (hBoundary : Tendsto (fun T => q.residual T / T) atTop (𝓝 0))
    (hPopulation : Tendsto (fun T => q.area T / T) atTop (𝓝 populationMean)) :
    populationMean = rate * mean :=
  tendsto_nhds_unique hPopulation (q.little hRate hMean hBoundary)

/-- Bounded customer sojourn and sublinear population imply a negligible boundary. -/
theorem residual_div_tendsto_zero (q : SamplePath) {D : ℝ}
    (hD : 0 ≤ D) (hbound : ∀ n, q.sojourn n ≤ D)
    (hPopulation : Tendsto (fun T => q.population T / T) atTop (𝓝 0)) :
    Tendsto (fun T => q.residual T / T) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact div_nonneg (q.residual_nonneg T) hT
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have h := div_le_div_of_nonneg_right (q.residual_le_bound_mul_population hD hbound T) hT
    simpa only [mul_div_assoc] using h
  · simpa only [mul_zero] using hPopulation.const_mul D

/-- Little's law with checkable sufficient conditions for the boundary remainder. -/
theorem little_of_bounded_sojourn (q : SamplePath) {rate mean D : ℝ}
    (hRate : Tendsto q.arrivalRate atTop (𝓝 rate))
    (hMean : Tendsto q.meanSojourn atTop (𝓝 mean))
    (hD : 0 ≤ D) (hbound : ∀ n, q.sojourn n ≤ D)
    (hPopulation : Tendsto (fun T => q.population T / T) atTop (𝓝 0)) :
    Tendsto (fun T => q.area T / T) atTop (𝓝 (rate * mean)) :=
  q.little hRate hMean (q.residual_div_tendsto_zero hD hbound hPopulation)

/-- Uniformly bounded residual residence is one simple sufficient boundary condition. -/
theorem residual_div_tendsto_zero_of_bounded (q : SamplePath) {B : ℝ}
    (hbound : ∀ T, 0 ≤ T → q.residual T ≤ B) :
    Tendsto (fun T => q.residual T / T) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact div_nonneg (q.residual_nonneg T) hT
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact div_le_div_of_nonneg_right (hbound T hT) hT
  · exact tendsto_id.const_div_atTop B

/-- A bounded population and bounded sojourn give a direct sufficient form of Little. -/
theorem little_of_uniform_bounds (q : SamplePath) {rate mean D B : ℝ}
    (hRate : Tendsto q.arrivalRate atTop (𝓝 rate))
    (hMean : Tendsto q.meanSojourn atTop (𝓝 mean))
    (hD : 0 ≤ D) (hSojourn : ∀ n, q.sojourn n ≤ D)
    (hPopulation : ∀ T, 0 ≤ T → q.population T ≤ B) :
    Tendsto (fun T => q.area T / T) atTop (𝓝 (rate * mean)) := by
  apply q.little hRate hMean
  apply q.residual_div_tendsto_zero_of_bounded (B := D * B)
  intro T hT
  exact (q.residual_le_bound_mul_population hD hSojourn T).trans
    (mul_le_mul_of_nonneg_left (hPopulation T hT) hD)

end LeanQueueingTheory.ContinuousTime.SamplePath
