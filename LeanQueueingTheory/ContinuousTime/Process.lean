import LeanQueueingTheory.ContinuousTime.LittleBoundary

/-!
# Measurable queueing processes from random customer lifetimes

Measurable arrival/departure coordinates and pathwise local finiteness produce a
jointly measurable population process. An almost-sure Little theorem then follows
from explicit almost-sure input limits. No Markov or stationary construction is claimed.
-/
namespace LeanQueueingTheory.ContinuousTime

open MeasureTheory Set Filter Topology

/-- A random family of causal locally finite customer ledgers. -/
structure QueueProcess (Ω : Type*) [MeasurableSpace Ω] where
  path : Ω → SamplePath
  measurable_arrival : ∀ n, Measurable (fun ω => (path ω).arrival n)
  measurable_departure : ∀ n, Measurable (fun ω => (path ω).departure n)

namespace QueueProcess

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Population jointly indexed by continuous time and outcome. -/
noncomputable def population (q : QueueProcess Ω) (t : ℝ) (ω : Ω) : ℝ :=
  (q.path ω).population t

/-- Coordinate-measurable lifetimes yield a jointly measurable population process. -/
theorem measurable_population (q : QueueProcess Ω) :
    Measurable (fun z : ℝ × Ω => q.population z.1 z.2) := by
  simp only [population, SamplePath.population_eq_tsum]
  apply Measurable.tsum
  intro n
  have ha : Measurable (fun z : ℝ × Ω => (q.path z.2).arrival n) :=
    (q.measurable_arrival n).comp measurable_snd
  have hd : Measurable (fun z : ℝ × Ω => (q.path z.2).departure n) :=
    (q.measurable_departure n).comp measurable_snd
  have hi : Measurable (fun z : ℝ × Ω =>
      if (q.path z.2).arrival n ≤ z.1 ∧ z.1 < (q.path z.2).departure n
      then (1 : ℝ) else 0) :=
    measurable_const.ite ((measurableSet_le ha measurable_fst).inter
      (measurableSet_lt measurable_fst hd)) measurable_const
  simpa only [present, Set.indicator_apply, Set.mem_Ico] using hi

/-- In particular, population is a random variable at each fixed time. -/
theorem measurable_population_at (q : QueueProcess Ω) (t : ℝ) :
    Measurable (q.population t) := by
  have hp : Measurable (fun ω : Ω => (t, ω)) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using q.measurable_population.comp hp

/-- Almost-sure Little's law; the input limits and boundary control remain explicit. -/
theorem ae_little (q : QueueProcess Ω) (P : Measure Ω) {rate mean : ℝ}
    (hRate : ∀ᵐ ω ∂P, Tendsto (q.path ω).arrivalRate atTop (𝓝 rate))
    (hMean : ∀ᵐ ω ∂P, Tendsto (q.path ω).meanSojourn atTop (𝓝 mean))
    (hBoundary : ∀ᵐ ω ∂P, Tendsto (fun T => (q.path ω).residual T / T) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun T => (q.path ω).area T / T) atTop (𝓝 (rate * mean)) := by
  filter_upwards [hRate, hMean, hBoundary] with ω hRate hMean hBoundary
  exact (q.path ω).little hRate hMean hBoundary

/-- Samplewise random limiting rates and customer means are allowed. -/
theorem ae_little_of_rate_and_mean (q : QueueProcess Ω) (P : Measure Ω) (rate mean : Ω → ℝ)
    (hRate : ∀ᵐ ω ∂P, Tendsto (q.path ω).arrivalRate atTop (𝓝 (rate ω)))
    (hMean : ∀ᵐ ω ∂P, Tendsto (q.path ω).meanSojourn atTop (𝓝 (mean ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun t => (q.path ω).area t / t) atTop (𝓝 (rate ω * mean ω)) := by
  filter_upwards [hRate, hMean] with ω hr hm
  exact (q.path ω).little_of_rate_and_mean hr hm

end QueueProcess
end LeanQueueingTheory.ContinuousTime
