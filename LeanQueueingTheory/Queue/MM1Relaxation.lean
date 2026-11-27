import LeanQueueingTheory.Queue.MM1Coupling

/-! # Convergence of the M/M/1 queue length in continuous time

Couple a queue started at a fixed level to one started in its geometric
equilibrium. Their difference vanishes eventually on each typical proposal
stream. Nonexpansiveness supplies an integrable bound, including for the
unbounded observable giving the mean queue length.
-/
namespace LeanQueueingTheory.MM1
open MeasureTheory ProbabilityTheory Set Filter
open LeanQueueingTheory.Probability LeanQueueingTheory.Markov LeanQueueingTheory.ContinuousTime
open scoped ENNReal NNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def population (e : Ω → Epochs) (t : ℝ≥0) (i : ℕ) (z : Ω × Innovation) :=
  lengthAt ((e z.1).count t) i z.2

private theorem measurable_population (e : Ω → Epochs) (hm : ∀ j, Measurable (fun w => (e w).time j))
    (t : ℝ≥0) (i : ℕ) : Measurable (population e t i) := by
  have h : Measurable (fun z : ℕ × Innovation => lengthAt z.1 i z.2) :=
    measurable_from_prod_countable_right (fun n => MarkedChain.measurable_after step n i)
  have hN : Measurable (fun w : Ω => (e w).count t) := Epochs.measurable_count hm measurable_const
  exact h.comp ((hN.comp measurable_fst).prodMk measurable_snd)

theorem population_law (r : Rates) (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → Epochs)
    (hm : ∀ j, Measurable (fun w => (e w).time j)) (hc : IsPoissonProcess (fun t w => (e w).count t) r.speed P)
    (t : ℝ≥0) (i : ℕ) : HasLaw (population e t i) (transition r t i) (P.prod (inputs r)) := by
  have hx := measurable_population e hm t i
  refine ⟨hx.aemeasurable,Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply hx hA, Measure.prod_apply (hx hA), transition,Uniformization.transition,Uniformization.mix_apply _ _ _ hA]
  have he (w : Ω) : inputs r (Prod.mk w ⁻¹' (population e t i ⁻¹' A)) = ((embedded r)^((e w).count t)) i A :=
    (length_after r i ((e w).count t)).measure_eq hA
  simp_rw [he]
  exact (hc.count_law t).lintegral_comp (f := fun n => ((embedded r)^n) i A) Measurable.of_discrete.aemeasurable

/-- Initializing independently with the equilibrium measure gives that same
measure at every time for the actual population process. -/
theorem stationary_population (r : Rates) (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → Epochs)
    (hm : ∀ j, Measurable (fun w => (e w).time j)) (hc : IsPoissonProcess (fun t w => (e w).count t) r.speed P)
    (t : ℝ≥0) : HasLaw (fun z : ℕ × (Ω × Innovation) => population e t z.1 z.2)
      (distribution r) ((distribution r).prod (P.prod (inputs r))) := by
  have hx : Measurable (fun z : ℕ × (Ω × Innovation) => population e t z.1 z.2) :=
    measurable_from_prod_countable_right (measurable_population e hm t)
  refine ⟨hx.aemeasurable,Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply hx hA, Measure.prod_apply (hx hA)]
  have he (j : ℕ) : (P.prod (inputs r)) (Prod.mk j ⁻¹' ((fun z : ℕ × (Ω × Innovation) =>
      population e t z.1 z.2) ⁻¹' A)) = transition r t j A :=
    (population_law r P e hm hc t j).measure_eq hA
  simp_rw [he]
  rw [← Measure.bind_apply hA (transition r t).aemeasurable]
  exact congrArg (fun v : Measure ℕ => v A) (stationary r t)

theorem observable_limit (r : Rates) (i : ℕ) (f : ℕ → ℝ) (L : ℝ≥0)
    (hf : ∀ a b, |f a - f b| ≤ L*|(a:ℝ)-b|) (hi : Integrable f (distribution r)) :
    Tendsto (fun t : ℝ≥0 => ∫ j, f j ∂transition r t i) atTop (𝓝 (∫ j, f j ∂distribution r)) := by
  let := isProbabilityMeasure_expMeasure (show 0 < (r.speed : ℝ) from r.speed_pos)
  let P := Exponential.gapLaw r.speed
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  obtain ⟨e,hm,_,hc⟩ := PoissonArrival.canonical_process r.speed r.speed_pos
  let Q := P.prod (inputs r)
  let R := (distribution r).prod Q
  let Y := fun t (z : ℕ × (Exponential.Gaps × Innovation)) => population e t i z.2
  let Z := fun t (z : ℕ × (Exponential.Gaps × Innovation)) => population e t z.1 z.2
  have hY (t) : HasLaw (Y t) (transition r t i) R :=
    (population_law r P e hm hc t i).comp measurePreserving_snd.hasLaw
  have hZ (t) : HasLaw (Z t) (distribution r) R := stationary_population r P e hm hc t
  let D := fun t z => f (Y t z)-f (Z t z)
  let b := fun z : ℕ × (Exponential.Gaps × Innovation) => (L:ℝ)*|(i:ℝ)-z.1|
  have hb : Integrable b R := (measurePreserving_fst (μ := distribution r) (ν := Q)).integrable_comp_of_integrable
    (((integrable_const (i:ℝ)).sub (integrable_population r)).abs.const_mul (L:ℝ))
  have hf' : Measurable f := .of_discrete
  have hD (t) : AEStronglyMeasurable (D t) R :=
    ((hf'.comp_aemeasurable (hY t).aemeasurable).sub (hf'.comp_aemeasurable (hZ t).aemeasurable)).aestronglyMeasurable
  have bound (t) (z) : ‖D t z‖ ≤ b z := by
    rw [Real.norm_eq_abs]
    exact (hf _ _).trans (mul_le_mul_of_nonneg_left (length_distance _ _ _ _) L.coe_nonneg)
  have hz : ∀ᵐ z ∂R, Tendsto (fun t => D t z) atTop (𝓝 0) := by
    have pull := ((measurePreserving_snd (μ := P) (ν := inputs r)).comp
      (measurePreserving_snd (μ := distribution r) (ν := Q))).quasiMeasurePreserving.tendsto_ae.eventually (coalescence r)
    filter_upwards [pull] with z hw
    have hcount : Tendsto (fun t : ℝ≥0 => (e z.2.1).count t) atTop atTop :=
      (e z.2.1).count_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    apply tendsto_const_nhds.congr'
    filter_upwards [hcount.eventually (hw i z.1)] with t ht
    change 0 = f (lengthAt _ i z.2.2)-f (lengthAt _ z.1 z.2.2)
    change lengthAt _ i z.2.2 = lengthAt _ z.1 z.2.2 at ht
    rw [ht,sub_self]
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := R) b (Eventually.of_forall hD)
    (Eventually.of_forall (fun t => ae_of_all _ (bound t))) hb hz
  have eq (t) : (∫ z, D t z ∂R) = (∫ j, f j ∂transition r t i) - ∫ j, f j ∂distribution r := by
    have hintZ : Integrable (fun z => f (Z t z)) R :=
      ((hZ t).measurePreserving (measurable_from_prod_countable_right (measurable_population e hm t))).integrable_comp_of_integrable hi
    have hintD := hb.mono' (hD t) (ae_of_all _ (bound t))
    have hintY : Integrable (fun z => f (Y t z)) R := by
      rw [show (fun z => f (Y t z)) = fun z => D t z + f (Z t z) from funext (fun _ => (sub_add_cancel _ _).symm)]
      exact hintD.add hintZ
    rw [show (∫ z, D t z ∂R) = _ from integral_sub hintY hintZ]
    exact congrArg₂ (· - ·) ((hY t).integral_comp hf'.aestronglyMeasurable) ((hZ t).integral_comp hf'.aestronglyMeasurable)
  simp only [integral_zero,eq] at lim
  simpa only [sub_add_cancel,zero_add] using lim.add_const (∫ j, f j ∂distribution r)

theorem population_probability_limit (r : Rates) (i : ℕ) (A : Set ℕ) :
    Tendsto (fun t : ℝ≥0 => (transition r t i).real A) atTop (𝓝 ((distribution r).real A)) := by
  classical
  let f := A.indicator (fun _ => (1:ℝ))
  have bound (a b : ℕ) : |f a-f b| ≤ (1 : ℝ≥0)*|(a:ℝ)-b| := by
    by_cases h : a=b
    · simp [h]
    have h1 : (1:ℝ) ≤ |(a:ℝ)-b| := by
      rcases lt_or_gt_of_ne h with hab | hab
      · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hab.le) : (a:ℝ)-b ≤ 0)]
        have : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab.le) : 0 ≤ (a:ℝ)-b)]
        have : (b:ℝ)+1 ≤ a := by exact_mod_cast hab
        linarith
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [f,ha,hb,h1]
  have h := observable_limit r i f 1 bound ((integrable_const (1:ℝ)).indicator .of_discrete)
  have eval (μ : Measure ℕ) : (∫ j, f j ∂μ) = μ.real A := integral_indicator_one .of_discrete
  simpa only [eval] using h

theorem mean_population_limit (r : Rates) (i : ℕ) :
    Tendsto (fun t : ℝ≥0 => ∫ j : ℕ, (j:ℝ) ∂transition r t i) atTop (𝓝 (r.rho/(1-r.rho))) := by
  simpa only [integral_population] using observable_limit r i (fun j => (j:ℝ)) 1 (by simp) (integrable_population r)

end LeanQueueingTheory.MM1
