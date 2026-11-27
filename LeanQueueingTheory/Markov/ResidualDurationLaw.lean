import LeanQueueingTheory.Markov.PeriodOccupation

/-! # Joint occupation by terminal phase and actual residual duration -/
namespace LeanQueueingTheory.Markov.ConservativeGenerator
open MeasureTheory ProbabilityTheory Matrix NormedSpace Set
open scoped Matrix.Norms.Operator ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (C : ConservativeGenerator I) (D : PeriodLaw)

private def window : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ z.1}

private theorem window_measurable : MeasurableSet window :=
  (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)

private noncomputable def density (i j : I) : ℝ × ℝ → ℝ≥0∞ :=
  window.indicator (fun z => ENNReal.ofReal (exp (z.2 • C.G) i j))

private theorem entry_continuous (i j : I) : Continuous (fun u : ℝ => exp (u • C.G) i j) :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).continuous.comp C.exp_continuous

private theorem density_measurable (i j : I) : Measurable (density C i j) :=
  ((entry_continuous C i j).comp continuous_snd).measurable.ennreal_ofReal.indicator window_measurable

/-- Calendar age is sampled with Lebesgue measure inside the selected period.
The phase transition up to that age weights the remaining duration. -/
noncomputable def residualLaw (i j : I) : Measure ℝ≥0 :=
  Measure.map (fun z : ℝ × ℝ => (z.1-z.2).toNNReal)
    ((D.law.prod volume).withDensity (density C i j))

noncomputable def discountValue (θ : ℝ) (x : ℝ≥0) := ENNReal.ofReal (Real.exp (-θ*x))

noncomputable def laplace (ν : Measure ℝ≥0) (θ : ℝ) := ∫⁻ x, discountValue θ x ∂ν

theorem laplace_zero (ν : Measure ℝ≥0) : laplace ν 0=ν univ := by simp [laplace,discountValue]

private theorem discounted_age (i j : I) (θ t : ℝ) (ht : 0≤t) :
    (∫⁻ u : ℝ, density C i j (t,u)*discountValue θ (t-u).toNNReal) =
    ENNReal.ofReal (∫ u in (0:ℝ)..t, Real.exp (θ*(u-t))*exp (u • C.G) i j) := by
  let f := fun u : ℝ => Real.exp (θ*(u-t))*exp (u • C.G) i j
  have fc : Continuous f := (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul (entry_continuous C i j)
  have nn (u) (hu : u∈Ioc 0 t) : 0≤f u := mul_nonneg (Real.exp_pos _).le ((C.exp_stochastic hu.1.le i).1 j)
  rw [intervalIntegral.integral_of_le ht,ofReal_integral_eq_lintegral_ofReal (fc.intervalIntegrable 0 t).1
    ((ae_restrict_mem measurableSet_Ioc).mono nn),←lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr; intro u
  by_cases h : u∈Ioc 0 t
  · have hw : (t,u)∈window:=h
    simp only [density,indicator_of_mem hw,indicator_of_mem h,discountValue,Real.coe_toNNReal _ (sub_nonneg.mpr h.2)]
    rw [mul_comm,←ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 3; ring
  · have hw : (t,u)∉window:=h
    simp [density,indicator_of_notMem hw,indicator_of_notMem h]

theorem residual_laplace {θ : ℝ} (hθ : 0≤θ) (i j : I) :
    laplace (C.residualLaw D i j) θ=ENNReal.ofReal (C.residual D θ i j) := by
  let F : Matrix I I ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  let f := fun t : ℝ => ∫ u in (0:ℝ)..t, Real.exp (θ*(u-t))*exp (u • C.G) i j
  have point (t : ℝ) : F (Queue.PeriodTransform.occupation C.G θ t)=f t := by
    have h : Continuous (fun u : ℝ => Real.exp (θ*(u-t)) • exp (u • C.G)) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul C.exp_continuous
    exact (F.intervalIntegral_comp_comm (h.intervalIntegrable 0 t)).symm
  have hi : Integrable f D.law := (F.integrable_comp (C.integrable_occupation D hθ)).congr (ae_of_all _ point)
  have nn : 0≤ᵐ[D.law] f := D.supported.mono fun t ht => intervalIntegral.integral_nonneg ht fun u hu =>
    mul_nonneg (Real.exp_pos _).le ((C.exp_stochastic hu.1 i).1 j)
  have mv : Measurable (discountValue θ) := by unfold discountValue; fun_prop
  have mh : Measurable (fun z : ℝ × ℝ => discountValue θ (z.1-z.2).toNNReal) := mv.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => (z.1-z.2).toNNReal))
  rw [C.residual_entry D hθ,ofReal_integral_eq_lintegral_ofReal hi nn,laplace,residualLaw,
    lintegral_map mv (by fun_prop),lintegral_withDensity_eq_lintegral_mul _ (density_measurable C i j) mh,
    lintegral_prod _ ((density_measurable C i j).mul mh).aemeasurable]
  exact lintegral_congr_ae (D.supported.mono fun t ht => discounted_age C i j θ t ht)

theorem residual_test (i j : I) (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x,f x ∂C.residualLaw D i j)=∫⁻ t,∫⁻ u in Ioc 0 t,
      ENNReal.ofReal (exp (u • C.G) i j)*f (t-u).toNNReal ∂volume ∂D.law := by
  have mh : Measurable (fun z : ℝ × ℝ => f (z.1-z.2).toNNReal) :=
    hf.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => (z.1-z.2).toNNReal))
  rw [residualLaw,lintegral_map hf (by fun_prop),lintegral_withDensity_eq_lintegral_mul _ (density_measurable C i j) mh,
    lintegral_prod _ ((density_measurable C i j).mul mh).aemeasurable]
  apply lintegral_congr; intro t
  rw [←lintegral_indicator measurableSet_Ioc]; apply lintegral_congr; intro u
  by_cases h:u∈Ioc 0 t
  · simp only [Pi.mul_apply,density,indicator_of_mem (show (t,u)∈window from h),indicator_of_mem h]
  · simp [density,indicator_of_notMem (show (t,u)∉window from h),indicator_of_notMem h]

instance residualLaw_finite (i j : I) : IsFiniteMeasure (C.residualLaw D i j) :=
  ⟨by rw [←laplace_zero,residual_laplace C D le_rfl]; exact ENNReal.ofReal_lt_top⟩

end LeanQueueingTheory.Markov.ConservativeGenerator
