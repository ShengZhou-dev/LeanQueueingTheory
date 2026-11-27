import LeanQueueingTheory.ContinuousTime.PASTA
import LeanQueueingTheory.Markov.ReversibleKernel

/-! # Observations of stationary systems and external arrivals to networks -/
namespace LeanQueueingTheory.Network
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
variable {Ω E F H A D I : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace H] {P : Measure Ω}

/-- Equality in law of every finite collection of forward and reflected
observation times on an interval. Arbitrary real-valued horizons are allowed. -/
def TimeReversible (X : ℝ → Ω → E) (P : Measure Ω) : Prop :=
  ∀ (k : ℕ) (t : Fin k → ℝ) (T : ℝ), (∀ i, t i ∈ Icc 0 T) →
    P.map (fun ω i => X (t i) ω) = P.map (fun ω i => X (T-t i) ω)

theorem reversible_observation {X : ℝ → Ω → E} (hm : ∀ t, Measurable (X t))
    (hr : TimeReversible X P) {f : E → F} (hf : Measurable f) :
    TimeReversible (fun t ω => f (X t ω)) P := by
  intro k t T ht
  have he := congrArg (Measure.map (fun v : Fin k → E => fun i => f (v i))) (hr k t T ht)
  have hmf : Measurable (fun v : Fin k → E => fun i => f (v i)) :=
    measurable_pi_lambda _ (fun i => hf.comp (measurable_pi_apply i))
  simpa only [Measure.map_map hmf (measurable_pi_lambda _ (fun i => hm (t i))),
    Measure.map_map hmf (measurable_pi_lambda _ (fun i => hm (T-t i))), Function.comp_def] using he

/-- State is jointly independent of the future-arrival and past-departure
records at each observation time. The record types can themselves be path spaces. -/
def QuasiReversible (state : ℝ → Ω → E) (future : ℝ → Ω → A) (past : ℝ → Ω → D) (P : Measure Ω) :=
  ∀ t, IndepFun (state t) (fun ω => (future t ω, past t ω)) P

theorem quasi_projections {state : ℝ → Ω → E} {future : ℝ → Ω → A} {past : ℝ → Ω → D}
    (h : QuasiReversible state future past P) (t : ℝ) :
    IndepFun (state t) (future t) P ∧ IndepFun (state t) (past t) P :=
  ⟨(h t).comp measurable_id measurable_fst, (h t).comp measurable_id measurable_snd⟩

/-- Jackson input theorem for external Poisson arrivals. The observed state
is the whole vector of network queue lengths. -/
theorem external_arrival_state [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : ContinuousTime.IsPoissonProcess N r P) (hr : 0 < r) (s : ℝ≥0)
    {other : Ω → H} (hm : Measurable other) (hind : IndepFun other (fun ω t => N t ω) P)
    {state : H × (Iic s → ℕ) → I → ℕ} (hq : Measurable state) (C : Set (I → ℕ)) (hc : MeasurableSet C) :
    let history := fun ω => (other ω, fun (t : Iic s) => N t ω)
    Tendsto (fun h : ℝ≥0 => (cond P (ContinuousTime.PASTA.arrivals N s h)).real ((state ∘ history) ⁻¹' C))
      (𝓝[>] 0) (𝓝 (P.real ((state ∘ history) ⁻¹' C))) :=
  ContinuousTime.PASTA.poisson_arrivals_see_time_averages hN hr s hm hind hq hc

end LeanQueueingTheory.Network
