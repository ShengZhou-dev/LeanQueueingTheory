import LeanQueueingTheory.Network.RoutedProcess

/-! # The state law, Poisson streams and joint history law in both time directions -/
namespace LeanQueueingTheory.Markov.MarkedRows.Model
open MeasureTheory ProbabilityTheory Set Network ContinuousTime Markov
open scoped ENNReal NNReal
variable {E L Ω : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  [MeasurableSpace L] [Countable L] [MeasurableSingletonClass L] [Nonempty L]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {speed : ℝ≥0} (N : CountPath Ω)
  (clock : IsPoissonProcess N speed P) (π : Measure E) [IsProbabilityMeasure π] (D : Model E L) (q : unitInterval)

/-- Each proposal uses the external flag attached to the physical label actually selected. -/
theorem physical_input (x : E) :
    ∀ᵐ m ∂D.noiseLaw,D.input (pick x m).1=m.1 := by
  rw [ae_iff]; apply measure_mono_null (t := ⋃ z : L × E,⋃ a : Bool,
    if D.input z.1=a then ∅ else {m : Noise E L | m.1=a ∧ pick x m=z})
  · intro m hm; refine mem_iUnion.mpr ⟨pick x m,mem_iUnion.mpr ⟨m.1,?_⟩⟩
    rw [if_neg hm]; exact ⟨rfl,rfl⟩
  · apply measure_iUnion_null; intro z; apply measure_iUnion_null; intro a
    by_cases h : D.input z.1=a <;> simp [h,D.row_atom,slice]

/-- The pre-event state at a positive-rate external arrival has its ordinary stationary law. -/
theorem external_arrival (positive : 0<(unitInterval.toNNReal D.p:ℝ≥0∞)) :
    HasLaw Prod.fst π (cond (π.prod D.noiseLaw) {z | D.input (pick z.1 z.2).1=true}) := by
  let A : Set (E × Noise E L) := {z | D.input (pick z.1 z.2).1=true}
  let Q := π.prod D.noiseLaw
  let F : Set (Noise E L) := Prod.fst ⁻¹' {true}
  have B : A=ᵐ[Q] univ ×ˢ F := by
    have eq : ∀ᵐ z ∂Q,D.input (pick z.1 z.2).1=z.2.1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((Measurable.of_discrete (f := D.input)).comp
        (measurable_fst.comp measurable_event)) (measurable_fst.comp measurable_snd))).mpr (.of_forall D.physical_input)
    filter_upwards [eq] with z hz; apply propext
    change (D.input (pick z.1 z.2).1=true) ↔ True ∧ z.2.1=true
    simp [hz]
  have base : D.noiseLaw F=(unitInterval.toNNReal D.p:ℝ≥0∞) := (D.input_law.measure_eq (measurableSet_singleton true)).trans (flags_true _)
  have totalA : Q A=(unitInterval.toNNReal D.p:ℝ≥0∞) := by rw [measure_congr B,Measure.prod_prod,measure_univ,one_mul,base]
  refine ⟨measurable_fst.aemeasurable,Measure.ext (fun U hU => ?_)⟩
  rw [Measure.map_apply measurable_fst hU,cond_apply' (measurable_fst hU)]
  change (Q A)⁻¹*Q (A ∩ Prod.fst ⁻¹' U)=π U
  rw [measure_congr (B.inter (Filter.EventuallyEq.rfl (f := Prod.fst ⁻¹' U))),show (univ ×ˢ F) ∩ Prod.fst ⁻¹' U=U ×ˢ F by ext; simp [and_comm],
    Measure.prod_prod,base,totalA,mul_left_comm,ENNReal.inv_mul_cancel positive.ne' ENNReal.coe_ne_top,mul_one]

def Properties : Prop :=
  let Q := QuasiNode.law P π D.noiseLaw
  IsPoissonProcess (D.node.arrivals N) (Probability.Poisson.keptRate speed D.p) Q ∧
  IsPoissonProcess (D.node.departures N) (Probability.Poisson.keptRate speed q) Q ∧
  ∀ T,HasLaw (D.node.population N T) π Q ∧ IndepFun (D.node.population N T)
    (fun z => (fun u : ℝ≥0 => D.node.arrivals N (T+u) z-D.node.arrivals N T z,
      fun t : Iic T => D.node.departures N t z)) Q

include clock
theorem properties (B : D.Balance (fun x => π {x}) q) : Properties (P := P) (speed := speed) N π D q := by
  have stat := D.stationary π B.station
  have flux := D.output_flux π q (fun y => (B.output y).trans (congrArg (·*π {y}) (flags_true q)))
  refine ⟨D.node.poisson_input N clock π D.noiseLaw D.p D.input_law,D.node.poisson_output N clock π D.noiseLaw q stat flux,?_⟩
  intro T; refine ⟨?_,D.node.independent_histories N clock π D.noiseLaw q stat flux T⟩
  let Q := Measure.infinitePi (fun _ : ℕ => D.noiseLaw)
  let v (n : ℕ) := fun z : E × (ℕ → Noise E L) => ((MarkedOutput.restart D.node.step)^[n] z).1
  have one := MarkedOutput.joint_of_flux _ π D.node.output D.node.step D.node.output_meas D.node.step_meas stat q flux
  have hv (n : ℕ) : MeasurePreserving (v n) (π.prod Q) π := by
    have h := MarkedOutput.split_law _ _ D.node.output_meas D.node.step_meas π D.noiseLaw _ one n
    change MeasurePreserving (Prod.fst ∘ MarkedOutput.splitAt D.node.output D.node.step n) _ _
    exact measurePreserving_fst.comp h
  have hm : Measurable (D.node.population N T) := (measurable_from_prod_countable_right (f := fun z : ℕ × (E × (ℕ → Noise E L)) => v z.1 z.2) (fun n => (hv n).measurable)).comp
    (((clock.measurable T).comp measurable_fst).prodMk measurable_snd)
  refine ⟨hm.aemeasurable,Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply hm hA,Measure.prod_apply (hm hA)]
  have cell (ω : Ω) : (π.prod Q) (Prod.mk ω ⁻¹' (D.node.population N T ⁻¹' A))=π A := (hv (N T ω)).hasLaw.measure_eq hA
  change (∫⁻ ω,(π.prod Q) (Prod.mk ω ⁻¹' (D.node.population N T ⁻¹' A)) ∂P)=_
  simp only [cell,lintegral_const,measure_univ,mul_one]

end LeanQueueingTheory.Markov.MarkedRows.Model
