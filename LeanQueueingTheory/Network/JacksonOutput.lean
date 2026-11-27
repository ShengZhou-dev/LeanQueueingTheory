import LeanQueueingTheory.Network.JacksonUniqueness
import LeanQueueingTheory.Markov.OutputThinning

/-! # The stationary Jackson output and input laws

Counting only exits to the outside gives a Poisson process at every station.
For an internal transfer the input theorem observes the other customers after
the selected customer has left the source and before it joins the destination.
-/
namespace LeanQueueingTheory.Network.Jackson
open MeasureTheory ProbabilityTheory Set LeanQueueingTheory.Markov LeanQueueingTheory.Probability ContinuousTime
open scoped BoundedEvents NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (R : Routing I) (e a v : I → ℝ≥0) (s : I → ℕ)
    (hs : ∀ i, 0 < s i) (ha : ∀ i, (a i:ℝ) < s i)

abbrev Source (I : Type*) := (I → ℕ) × (ℕ → BoundedEvents.Draw (I → ℕ) (Label I))

noncomputable abbrev sourceLaw := (jacksonLaw a s hs ha).prod (Measure.infinitePi
  (fun _ : ℕ => (events R e v s).drawLaw))

noncomputable def exitCount {Ω : Type*} (N : CountPath Ω) (i : I) (t : ℝ≥0) (z : Ω × Source I) :=
  BernoulliBlocks.tally (N t z.1) (MarkedOutput.marks
    (BoundedEvents.flag (.inr (.inl i) : Label I)) (events R e v s).next z.2)

theorem output {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : CountPath Ω) (hN : IsPoissonProcess N (events R e v s).speed P)
    (ht : R.Traffic e (fun i => a i*v i)) (i : I) :
    IsPoissonProcess (exitCount R e v s N i) (a i*v i*R.exitProb i) (P.prod (sourceLaw R e a v s hs ha)) := by
  let J := events R e v s
  let x := a i*v i*R.exitProb i
  have exit_le : R.exitProb i ≤ 1 := by
    change (R.exitProb i:ℝ) ≤ 1
    linarith [R.row_sum i, Finset.sum_nonneg (s := Finset.univ) (fun j _ => (R.route i j).coe_nonneg)]
  have bound : x ≤ J.speed := calc
    x ≤ a i*v i := mul_le_of_le_one_right zero_le exit_le
    _ ≤ (s i:ℝ≥0)*v i := mul_le_mul_of_nonneg_right (by exact_mod_cast (ha i).le) zero_le
    _ ≤ ∑ j, (s j:ℝ≥0)*v j := Finset.single_le_sum (f := fun j => (s j:ℝ≥0)*v j) (fun _ _ => zero_le) (Finset.mem_univ i)
    _ ≤ 1 + ((∑ j, e j) + ∑ j, (s j:ℝ≥0)*v j) := (le_add_self).trans le_add_self
  let p : unitInterval := ⟨(x/J.speed:ℝ≥0),NNReal.coe_nonneg _,by exact_mod_cast (div_le_one J.positive).mpr bound⟩
  have hx : unitInterval.toNNReal p * J.speed = x := div_mul_cancel₀ _ J.positive.ne'
  have hrate : Poisson.keptRate J.speed p = x := by
    change J.speed * unitInterval.toNNReal p = x
    rw [mul_comm,hx]
  have inv := J.invariant _ (flux_balance R e a v s hs ha ht)
  rw [← show Poisson.keptRate J.speed p = a i*v i*R.exitProb i from hrate]
  apply J.output_process N hN _ inv (.inr (.inl i)) p
  intro j
  rw [hx]
  exact exit_flux R e a v s hs ha j i

private theorem conditional_of_flux {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Countable E] [MeasurableSingletonClass E] (P : Measure Ω) [IsProbabilityMeasure P]
    (π : Measure E) [IsProbabilityMeasure π] {F : Set Ω} (_hF : MeasurableSet F) {g : Ω → E}
    (hg : Measurable g) (r c : ℝ≥0) (hr : 0 < r) (hc : 0 < c)
    (flux : ∀ j, P (F ∩ g ⁻¹' {j}) * (c:ℝ≥0∞) = π {j} * (r:ℝ≥0∞)) :
    HasLaw g π (cond P F) := by
  let q : ℝ≥0∞ := ((r/c:ℝ≥0):ℝ≥0∞)
  have eq : (P.restrict F).map g = q • π := by
    apply Measure.ext_of_singleton
    intro j
    rw [Measure.map_apply hg (measurableSet_singleton _),Measure.restrict_apply (hg (measurableSet_singleton _)),
      inter_comm,Measure.smul_apply,smul_eq_mul]
    apply (ENNReal.mul_left_inj (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mp
    rw [flux,mul_right_comm q,show q * (c:ℝ≥0∞) = r by
      rw [show q = ((r/c:ℝ≥0):ℝ≥0∞) by rfl,← ENNReal.coe_mul,div_mul_cancel₀ _ hc.ne'],mul_comm]
  have mass : P F = q := by
    have h := congrArg (fun m : Measure E => m univ) eq
    simpa [Measure.map_apply hg] using h
  refine ⟨hg.aemeasurable,?_⟩
  rw [ProbabilityTheory.cond,Measure.map_smul,eq,mass,smul_smul,ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr (div_pos hr hc).ne')
    ENNReal.coe_ne_top,one_smul]

theorem internal_arrival (i j : I) (hroute : 0 < a i*v i*R.route i j) :
    let J := events R e v s
    let π := jacksonLaw a s hs ha
    HasLaw (fun z : (I → ℕ) × BoundedEvents.Draw (I → ℕ) (Label I) => removeCustomer z.1 i) π
      (cond (π.prod J.drawLaw) {z | BoundedEvents.selected z = some (.inr (.inr (i,j)))}) := by
  intro J π
  apply conditional_of_flux (π.prod J.drawLaw) π (F := {z | BoundedEvents.selected z = some (.inr (.inr (i,j)))})
    (g := fun z => removeCustomer z.1 i) (BoundedEvents.measurable_selected (measurableSet_singleton _))
    ((Measurable.of_discrete (f := fun k => removeCustomer k i)).comp measurable_fst) _ J.speed hroute J.positive
  intro n
  exact (J.recorded_flux π (.inr (.inr (i,j))) (fun k => removeCustomer k i) n).trans
    (departure_remainder a v s hs ha n i (R.route i j))


theorem external_arrival (j : I) (he : 0 < e j) :
    let J := events R e v s
    let π := jacksonLaw a s hs ha
    HasLaw Prod.fst π (cond (π.prod J.drawLaw) {z | BoundedEvents.selected z = some (.inl j)}) := by
  intro J π
  apply conditional_of_flux (π.prod J.drawLaw) π (F := {z | BoundedEvents.selected z = some (.inl j)})
    (g := Prod.fst) (BoundedEvents.measurable_selected (measurableSet_singleton _)) measurable_fst _ J.speed he J.positive
  intro n
  have h := J.recorded_flux π (.inl j) id n
  change (π.prod J.drawLaw) {z | BoundedEvents.selected z = some (.inl j) ∧ z.1=n} * (J.speed:ℝ≥0∞) = _
  simpa only [id_eq,tsum_ite_eq,J,events,rate] using h

/-- At an actual internal transfer, the full pre-service population cannot
be empty. Its stationary time law, by contrast, assigns positive mass there. -/
theorem before_transfer (i j : I) :
    let J := events R e v s
    let π := jacksonLaw a s hs ha
    let Q := cond (π.prod J.drawLaw) {z | BoundedEvents.selected z = some (.inr (.inr (i,j)))}
    Q (Prod.fst ⁻¹' {0}) = 0 ∧ 0 < π {0} := by
  intro J π Q
  constructor
  · let l : Label I := .inr (.inr (i,j))
    have h := J.recorded_flux π l id (0 : I → ℕ)
    simp only [id_eq,tsum_ite_eq] at h
    have zeroRate : J.rate 0 l = 0 := by simp [J,l,events,rate,service]
    rw [zeroRate,ENNReal.coe_zero,mul_zero] at h
    have hz := (mul_eq_zero.mp h).resolve_right (ENNReal.coe_ne_zero.mpr J.positive.ne')
    rw [show Q = ProbabilityTheory.cond (π.prod J.drawLaw) {z | BoundedEvents.selected z = some l} from rfl,
      cond_apply' (measurable_fst (measurableSet_singleton _))]
    change _ * (π.prod J.drawLaw) {z | BoundedEvents.selected z = some l ∧ z.1=0} = 0
    rw [hz,mul_zero]
  · suffices 0 < π.real {0} from ENNReal.toReal_pos_iff.mp this |>.1
    rw [show π = jacksonLaw a s hs ha from rfl,jackson_mass]
    apply Finset.prod_pos
    intro k _
    let r := Queue.MultiServer.rates (a k) (s k) (hs k) none
    change 0 < r.weight 0 / ∑' n, r.weight n
    exact div_pos (by change 0 < (1:ℝ); norm_num)
      (r.normalizer_pos (Queue.MultiServer.infinite_normalizer _ _ (hs k) (ha k)).summable)

/-- Arrival sampling at any fixed index of the stationary proposal sequence. -/
theorem arrival_at (ht : R.Traffic e (fun i => a i*v i)) (k : ℕ) (i j : I)
    (hroute : 0 < a i*v i*R.route i j) :
    let J := events R e v s
    let π := jacksonLaw a s hs ha
    let P := sourceLaw R e a v s hs ha
    let A := {z | BoundedEvents.selected z = some (.inr (.inr (i,j)) : Label I)}
    HasLaw (fun z => removeCustomer (J.proposal k z).1 i) π (cond P (J.proposal k ⁻¹' A)) := by
  intro J π P A
  have hπ := J.invariant π (flux_balance R e a v s hs ha ht)
  exact (internal_arrival R e a v s hs ha i j hroute).comp
    (J.proposal_conditioned π hπ k (A := A) (BoundedEvents.measurable_selected (measurableSet_singleton _)))

end LeanQueueingTheory.Network.Jackson
