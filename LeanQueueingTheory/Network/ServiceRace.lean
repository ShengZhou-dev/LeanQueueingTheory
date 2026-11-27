import LeanQueueingTheory.Network.ServiceMarks

/-! # The next completion among independent residual service clocks -/
namespace LeanQueueingTheory.Network.ServiceBox
open MeasureTheory Set
open scoped ENNReal
variable {n : ℕ} (v : Ages n) (W : Fin (n+1) → WorkLaw)

noncomputable def clockFlux (fresh : Bool) : Measure (Ages n) :=
  ∑ j, ENNReal.ofReal (v j) • productLaw W (some j) fresh

instance (b : Bool) : IsFiniteMeasure (clockFlux v W b) := by
  constructor
  simp only [clockFlux,Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

@[fun_prop] theorem measurable_faceWork (b : Bool) (j : Fin (n+1)) :
    Measurable (fun p : Ages n × Face n => faceWork b p.1 j p.2) := by
  cases b
  · exact (measurable_start j).comp measurable_snd
  · exact measurable_fst.sub ((measurable_start j).comp measurable_snd)

private theorem measurable_face_average (j : Fin (n+1)) (b : Bool) {f : Ages n → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun L => ∫⁻ y in faceBox L j, f (faceWork b L j y) := by
  simp_rw [← lintegral_indicator (measurable_faceBox _ j)]
  apply Measurable.lintegral_prod_right' (f := fun p : Ages n × Face n =>
    (faceBox p.1 j).indicator (fun y => f (faceWork b p.1 j y)) p.2)
  have m : MeasurableSet {p : Ages n × Face n | p.2 ∈ faceBox p.1 j} := by
    change MeasurableSet {p : Ages n × Face n | ∀ i, 0 < p.2 i ∧ p.2 i < p.1 (j.succAbove i)}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_lt (measurable_const (a := (0:ℝ)))
      ((measurable_pi_apply i).comp measurable_snd)).inter (measurableSet_lt
      ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply _).comp measurable_fst))
  exact (hf.comp (measurable_faceWork b j)).indicator m

private theorem mix_flux (b : Bool) {f : Ages n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ L, (∑ j, ENNReal.ofReal (v j)*(∫⁻ y in faceBox L j, f (faceWork b L j y)))
      ∂Measure.pi (fun i => (W i).law)) = ∫⁻ x, f x ∂clockFlux v W b := by
  rw [lintegral_finsetSum (f := fun j L => ENNReal.ofReal (v j)*(∫⁻ y in faceBox L j, f (faceWork b L j y))) _ (fun j _ => measurable_const.mul (measurable_face_average j b hf))]
  simp_rw [lintegral_const_mul _ (measurable_face_average _ _ hf),mixed_face W _ b hf]
  simp only [clockFlux,lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul]

private theorem lengths_nonnegative : ∀ᵐ L ∂Measure.pi (fun i => (W i).law), ∀ i, 0 ≤ L i := by
  rw [ae_all_iff]
  exact fun i => (measurePreserving_eval (fun i => (W i).law) i).quasiMeasurePreserving.ae (W i).nonneg

noncomputable def accumulate {X : Type*} (f : X → ℝ≥0∞) (observe : Ages n → ℝ → X) (z : Ages n) :=
  ∫⁻ t in Ioo 0 (clock v z), f (observe z t)

theorem measurable_accumulate {X : Type*} [MeasurableSpace X] {f : X → ℝ≥0∞} (hf : Measurable f)
    {observe : Ages n → ℝ → X} (ho : Measurable (Function.uncurry observe)) :
    Measurable (accumulate v f observe) := by
  let D := {p : Ages n × ℝ | 0 < p.2 ∧ p.2 < clock v p.1}
  have mD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((continuous_clock v).measurable.comp measurable_fst))
  change Measurable (fun z => ∫⁻ t in Ioo 0 (clock v z), f (observe z t))
  simp_rw [← lintegral_indicator measurableSet_Ioo]
  exact Measurable.lintegral_prod_right' (f := D.indicator (fun p => f (observe p.1 p.2))) ((hf.comp ho).indicator mD)

theorem race_occupation (hv : ∀ i, 0 ≤ v i) (ha : (running v).Nonempty) {f : Ages n → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, f x ∂productLaw W none false) =
      ∫⁻ z, (∫⁻ t in Ioo 0 (clock v z), f (travel v z (-t))) ∂clockFlux v W true := by
  let F := accumulate v f (fun z t => travel v z (-t))
  have mF : Measurable F := measurable_accumulate v hf (by unfold Function.uncurry travel; fun_prop)
  change _ = ∫⁻ z, F z ∂clockFlux v W true
  rw [← mixed_box W hf,← mix_flux v W true mF]
  apply lintegral_congr
  intro L
  have mr : Measurable (fun x => f (reflect L x)) := hf.comp (measurable_const.sub measurable_id)
  rw [← reflect_box L hf,occupation v L hv ha mr]
  have E (z : Ages n) : (∫⁻ t in Ioo 0 (flightTime v L z), f (reflect L (travel v z t))) =
      F (reflect L z) := by simp only [F,accumulate,flightTime,reflect_travel]
  simp_rw [E]
  exact flux_integral v L (f := fun z => F (reflect L z)) (mF.comp (measurable_const.sub measurable_id))

/-- The exhausted coordinate is zero. Conditional on which clock rang, all
other residuals have their independent equilibrium work distributions. -/
theorem race_exit (hv : ∀ i, 0 ≤ v i) (ha : (running v).Nonempty) :
    (clockFlux v W true).map (entrance v) = clockFlux v W false := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hE : Measurable (fun z => f (entrance v z)) := hf.comp (measurable_entrance v)
  rw [lintegral_map hf (measurable_entrance v),← mix_flux v W true hE,← mix_flux v W false hf]
  apply lintegral_congr_ae
  filter_upwards [lengths_nonnegative W] with L hp
  have m : Measurable (fun z => entrance v (reflect L z)) :=
    (measurable_entrance v).comp (measurable_const.sub measurable_id)
  have eq := congrArg (fun M : Measure (Ages n) => ∫⁻ z, f z ∂M) (exit_flux_nonneg v L hv hp ha)
  change (∫⁻ z, f z ∂Measure.map _ _) = _ at eq
  rw [lintegral_map hf m,flux_integral v L (f := fun z => f (entrance v (reflect L z))) (hf.comp m),
    flux_integral v L hf] at eq
  exact eq

end LeanQueueingTheory.Network.ServiceBox
