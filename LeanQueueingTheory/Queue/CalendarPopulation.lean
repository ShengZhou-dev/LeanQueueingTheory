import LeanQueueingTheory.Queue.CalendarAge
import LeanQueueingTheory.Queue.PopulationExponent
import LeanQueueingTheory.Markov.ServiceFlightStationarity

/-! # The stationary calendar-time GI/GI/1 population and its tail

The event shift advances to the next arrival; each mark here stores the gap
immediately preceding that arrival. Between two events the age increases at
unit speed and customers leave in their FCFS completion order.
-/
namespace LeanQueueingTheory.Queue.GIGITail
open MeasureTheory ProbabilityTheory Set Filter Real
open LeanQueueingTheory.Probability.IidSequence LeanQueueingTheory.Markov.ServiceFlight
open LeanQueueingTheory.Probability.LargeDeviations
open scoped ENNReal NNReal Topology
noncomputable section

abbrev EventStream := ℤ → Mark
def past (u : EventStream) (n : ℕ) := u (-(n:ℤ))
def advance (u : EventStream) (i : ℤ) := u (i+1)
@[fun_prop] theorem measurable_past : Measurable past := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
@[fun_prop] theorem measurable_advance : Measurable advance := measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem past_advance (u : EventStream) : past (advance u) = prepend (u 1) (past u) := by
  funext i; cases i <;> simp [advance,past,prepend]

def calendarModel : Model EventStream ℝ≥0∞ where
  duration := fun u => gap (u 1)
  measurable_duration := by fun_prop
  nonneg := fun u => (u 1).2.coe_nonneg
  observe := fun p => population (past p.1) p.2
  measurable_observe := measurable_population.comp ((measurable_past.comp measurable_fst).prodMk measurable_snd)
  jump := Kernel.deterministic advance measurable_advance
  markov := inferInstance

variable {V U : Measure ℝ≥0} [IsProbabilityMeasure V] [IsProbabilityMeasure U]

theorem calendar_event_invariant : calendarModel.jump.Invariant (traffic V U) := by
  change (traffic V U).bind (fun u => Measure.dirac (advance u)) = traffic V U
  rw [Measure.bind_dirac_eq_map _ measurable_advance]
  exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective (1:ℤ))

/-- At an arrival the gap to the next customer is independent of the entire past. -/
theorem next_gap_past : HasLaw (fun u : EventStream => ((u 1).2,past u))
    (U.prod (histories V U)) (traffic V U) := by
  let reads := fun (u : EventStream) (i : ℕ) => u (1-(i:ℤ))
  have hr : HasLaw reads (histories V U) (traffic V U) :=
    ⟨(measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)).aemeasurable,
      Measure.map_infinitePi_infinitePi_of_inj (f := fun i : ℕ => 1-(i:ℤ)) (by intro i j h; exact Nat.cast_injective (R := ℤ) (sub_right_inj.mp h))⟩
  have hp := ((measurePreserving_snd (μ := V) (ν := U)).prod (MeasurePreserving.id (histories V U))).hasLaw
  have whole := hp.comp ((head_tail_law (V.prod U)).comp hr)
  convert whole using 1
  funext u
  change ((u 1).2,past u) = ((u (1-(0:ℕ):ℤ)).2,suffix 1 (reads u))
  apply Prod.ext
  · simp
  · funext i; simp [past,suffix,reads]

private theorem measurable_slice {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : ℝ≥0 × History => ∫⁻ a in Ico 0 (p.1:ℝ), f (population p.2 a)) := by
  simp_rw [←lintegral_indicator measurableSet_Ico]
  apply Measurable.lintegral_prod_right' (f := fun p : (ℝ≥0 × History) × ℝ =>
    (Ico 0 (p.1.1:ℝ)).indicator (fun a => f (population p.1.2 a)) p.2)
  have ms : MeasurableSet {p : (ℝ≥0 × History) × ℝ | 0 ≤ p.2 ∧ p.2 < (p.1.1:ℝ)} :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (by fun_prop))
  exact (hf.comp (measurable_population.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).indicator ms

/-- The age marginal and the iid past reconstruct the full stationary
occupation law; the identity holds for every nonnegative measurable reward. -/
theorem snapshot_occupation (hu : Integrable NNReal.toReal U) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂snapshot (calendarAge U) V U) =
      (ENNReal.ofReal (clockMean U))⁻¹ * ∫⁻ u, (∫⁻ a in Ico 0 (calendarModel.duration u),
        f (calendarModel.observe (u,a))) ∂traffic V U := by
  let F := fun p : ℝ≥0 × History => population p.2 (p.1:ℝ)
  have mF : Measurable F := measurable_population.comp (measurable_snd.prodMk (measurable_coe_nnreal_real.comp measurable_fst))
  rw [snapshot,lintegral_map hf mF,lintegral_prod (fun z => f (F z)) (hf.comp mF).aemeasurable,
    calendarAge_integral hu (f := fun a => ∫⁻ w, f (F (a,w)) ∂histories V U) ((hf.comp mF).lintegral_prod_right')]
  congr 1
  let G := fun p : ℝ≥0 × History => ∫⁻ a in Ico 0 (p.1:ℝ), f (population p.2 a)
  have dist := (next_gap_past (V := V) (U := U)).lintegral_comp (f := G) (measurable_slice hf).aemeasurable
  change _ = ∫⁻ u, G ((u 1).2,past u) ∂traffic V U
  rw [dist,lintegral_prod G (measurable_slice hf).aemeasurable]
  apply lintegral_congr; intro g
  change (∫⁻ a in Ico 0 (g:ℝ), ∫⁻ w, f (population w (a.toNNReal:ℝ)) ∂histories V U) =
    ∫⁻ w, (∫⁻ a in Ico 0 (g:ℝ), f (population w a)) ∂histories V U
  rw [lintegral_lintegral_swap (f := fun w a => f (population w a)) (hf.comp measurable_population).aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ico
  exact fun a ha => by rw [Real.coe_toNNReal _ ha.1]

/-- The calendar distribution is invariant at every deterministic later time. -/
theorem calendar_stationary (hu : Integrable NNReal.toReal U) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) (bound : ∀ x, f x ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (ENNReal.ofReal (clockMean U))⁻¹ * (∫⁻ z, (∫⁻ u in Ico 0 (calendarModel.duration z),
      future calendarModel f (z,t+u)) ∂traffic V U) = ∫⁻ x, f x ∂snapshot (calendarAge U) V U := by
  rw [stationary calendarModel (traffic V U) calendar_event_invariant hf bound ht,snapshot_occupation hu hf]

/-- Revised theorem 8.4 at stationary calendar time, for real population
thresholds and a positive finite cumulant root. -/
theorem population_exponent (hv : Integrable NNReal.toReal V) (hu : Integrable NNReal.toReal U)
    (stable : clockMean V < clockMean U) {θ : ℝ} (hθ : 0 < θ)
    (moment : Integrable (fun z : ℝ≥0 => exp (θ*(z:ℝ))) V)
    (root : clockCGF V θ + clockCGF U (-θ) = 0) :
    Tendsto (fun q : ℝ => logScale (snapshot (calendarAge U) V U (Ici (ENNReal.ofReal q))) q) atTop
      (𝓝 ((-clockCGF V θ:ℝ):EReal)) := by
  let := calendarAge_probability hu ((integral_nonneg (μ := V) NNReal.coe_nonneg).trans_lt stable)
  exact snapshot_exponent (calendarAge U) hv hu stable hθ moment root

/-- Calendar overflow probability after running the queue for another t units
from its equilibrium observation position. -/
def calendarTail (V U : Measure ℝ≥0) [IsProbabilityMeasure V] [IsProbabilityMeasure U]
    (t q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (clockMean U))⁻¹ * ∫⁻ z, (∫⁻ a in Ico 0 (calendarModel.duration z),
    future calendarModel ((Ici (ENNReal.ofReal q)).indicator (fun _ => 1)) (z,t+a)) ∂traffic V U

theorem calendarTail_eq (hu : Integrable NNReal.toReal U) {t : ℝ} (ht : 0 ≤ t) (q : ℝ) :
    calendarTail V U t q = snapshot (calendarAge U) V U (Ici (ENNReal.ofReal q)) := by
  let B := Ici (ENNReal.ofReal q)
  have m : MeasurableSet B := measurableSet_Ici
  have bd (x : ℝ≥0∞) : B.indicator (fun _ => (1:ℝ≥0∞)) x ≤ 1 := by
    by_cases h : x ∈ B <;> simp [h]
  exact (calendar_stationary (V := V) hu (measurable_const.indicator m) bd ht).trans (by
    rw [lintegral_indicator m]; simp [B])

/-- At each deterministic observation time the evolved queue has the same
real-threshold exponent. -/
theorem population_exponent_at (hv : Integrable NNReal.toReal V) (hu : Integrable NNReal.toReal U)
    (stable : clockMean V < clockMean U) {θ : ℝ} (hθ : 0 < θ)
    (moment : Integrable (fun z : ℝ≥0 => exp (θ*(z:ℝ))) V)
    (root : clockCGF V θ + clockCGF U (-θ) = 0) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun q : ℝ => logScale (calendarTail V U t q) q) atTop (𝓝 ((-clockCGF V θ:ℝ):EReal)) := by
  simp_rw [calendarTail_eq hu ht]
  exact population_exponent hv hu stable hθ moment root

end
end LeanQueueingTheory.Queue.GIGITail
