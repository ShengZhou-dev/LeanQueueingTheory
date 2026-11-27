import LeanQueueingTheory.Network.ServicePopulation

/-! # The normalized BCMP probability law and its residual-work evolution -/
namespace LeanQueueingTheory.Network.ResidualNetwork
open ServiceBox MeasureTheory Set
open scoped ENNReal
variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (C : S → Cell)

theorem timeLaw_population (p : PMF S) : (timeLaw C p).map Prod.fst = p.toMeasure := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_fst,timeLaw,mixture_integral C _ _ (f := fun x => f x.1) (hf.comp measurable_fst)]
  simp only [pack,lintegral_const,measure_univ,mul_one]
  rw [lintegral_countable']
  simp [PMF.toMeasure_apply_singleton,mul_comm]

theorem timeLaw_probability (p : PMF S) : IsProbabilityMeasure (timeLaw C p) := by
  constructor
  have eq := congrArg (fun μ : Measure S => μ univ) (timeLaw_population C p)
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ] using eq

omit [Countable S] [MeasurableSingletonClass S] in
theorem event_mass (w : S → ℝ≥0∞) (b : Bool) : eventLaw C w b univ =
    ∑' x, w x * ∑ j, ENNReal.ofReal ((C x).speed j) := by
  simp only [eventLaw,mixture,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_pack ..) MeasurableSet.univ,preimage_univ,clockFlux,
    Measure.coe_finsetSum,Finset.sum_apply,measure_univ,mul_one]

end LeanQueueingTheory.Network.ResidualNetwork

namespace LeanQueueingTheory.Network.BCMP.ServiceOrder.Component.Census
open MeasureTheory ResidualNetwork
open scoped ENNReal NNReal
variable {A : Component} {G : Type} [Fintype G] [DecidableEq G]
variable (N : Census A G) (gate : G → ℕ → ℝ≥0) (fixed : (G → ℕ) → Prop)

noncomputable def weight (x : A.Config) :=
  Speeds.populationWeight A (fun y => potential gate fixed (N.population y)) x

noncomputable def law (pos : (∑' x, N.weight gate fixed x) ≠ 0) (fin : (∑' x, N.weight gate fixed x) ≠ ∞) :=
  PMF.normalize (N.weight gate fixed) pos fin

variable [MeasurableSpace A.Config] [MeasurableSingletonClass A.Config] [Countable A.Config]

/-- The snapshot distribution has the normalized product of discipline-specific
word weights, multiplied by the chain-population potential. The expectation
holds at every real observation time for the actual residual-service process. -/
theorem bcmp (R : A.Label → PMF A.Label)
    (traffic : ∀ l, (∑' k, (A.traffic k : ℝ≥0∞) * R k l) = A.traffic l)
    (chain : ∀ k l, R k l ≠ 0 → N.group k = N.group l)
    (openGroup : ∀ k, N.external k = true → ∀ n, fixed n ↔ fixed (addCustomer n (N.group k)))
    (active : ∀ x, ∃ j, 0 < A.rate x j * N.multiplier gate x j)
    (pos : (∑' x, N.weight gate fixed x) ≠ 0) (fin : (∑' x, N.weight gate fixed x) ≠ ∞)
    (meanEvents : (∑' x, N.law gate fixed pos fin x *
        ∑ j, ENNReal.ofReal (((N.speeds gate active).cell x).speed j)) < ∞)
    {f : State A.Config → ℝ≥0∞} (hf : Measurable f) (bound : ∀ z, f z ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    let V := N.speeds gate active
    let π := N.law gate fixed pos fin
    (∫⁻ z, LeanQueueingTheory.Markov.ServiceFlight.future (dynamics V.cell (V.physical.dispatcher R).kernel)
      f (z,t) ∂timeLaw V.cell π) = ∫⁻ z, f z ∂timeLaw V.cell π := by
  let V := N.speeds gate active
  let c := (∑' x, N.weight gate fixed x)⁻¹
  let h := fun y => c * potential gate fixed (N.population y)
  let b := fun y k => c * potential gate fixed (addCustomer (N.population y) (N.group k))
  have scaled : V.Compatible h b := by
    intro s u
    have raw := N.compatible gate fixed active openGroup s u
    exact (mul_assoc ..).trans (congrArg (c * ·) raw)
  have eq : Speeds.populationWeight A h = (N.law gate fixed pos fin : A.Config → ℝ≥0∞) := by
    funext x
    change (c * potential gate fixed (N.population x)) * A.weight x =
      (potential gate fixed (N.population x) * A.weight x) * c
    ac_rfl
  let : IsFiniteMeasure (eventLaw V.cell (Speeds.populationWeight A h) true) :=
    ⟨by rw [event_mass,eq]; exact meanEvents⟩
  have same (y : A.Config) (k l : A.Label) (p : R k l ≠ 0) : b y k = b y l := by
    simp only [b,chain k l p]
  have result := V.product_stationary R traffic h b scaled same hf bound ht
  simpa only [eq] using result

end LeanQueueingTheory.Network.BCMP.ServiceOrder.Component.Census
