import LeanQueueingTheory.ContinuousTime.RenewalTransform

/-! # Mean residual lifetime from the occupation measure

Integrating the remaining distance to the end of each interval gives a
triangle of area one half its squared length. -/
namespace LeanQueueingTheory.ContinuousTime.EquilibriumInterval
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem residual_mean (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable id μ)
    (hm : 0 < ∫ x, x ∂μ) (hs : Integrable (fun x => x^2) μ) :
    Integrable id (residualLaw μ) ∧ ∫ x, x ∂residualLaw μ = (∫ x, x^2 ∂μ)/(2*∫ x, x ∂μ) := by
  let D := region
  have hD : MeasurableSet D := (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)
  have mass := mass_eq_mean μ hp hi
  rw [occupation,Measure.restrict_apply_univ] at mass
  let f := fun z : ℝ × ℝ => ENNReal.ofReal (z.2-z.1)
  have eq : (∫⁻ x, ENNReal.ofReal x ∂residualLaw μ) =
      (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ * ENNReal.ofReal ((∫ x, x^2 ∂μ)/2) := by
    rw [residualLaw,lintegral_map (by fun_prop) (by fun_prop),joint,ProbabilityTheory.cond,
      lintegral_smul_measure,smul_eq_mul,mass]
    change _ * (∫⁻ z in D, f z ∂volume.prod μ) = _
    rw [←lintegral_indicator hD,lintegral_prod_symm' _ ((show Measurable f by fun_prop).indicator hD)]
    have slice (x : ℝ) (hx : 0≤x) : (∫⁻ u, D.indicator f (u,x)) = ENNReal.ofReal (x^2/2) := by
      have eq (u : ℝ) : D.indicator f (u,x) = (Ico 0 x).indicator (fun y => ENNReal.ofReal (x-y)) u := by
        by_cases h : u ∈ Ico 0 x
        · rw [indicator_of_mem (show (u,x) ∈ D from h),indicator_of_mem h]
        · rw [indicator_of_notMem (show (u,x) ∉ D from h),indicator_of_notMem h]
      simp_rw [eq]
      rw [lintegral_indicator measurableSet_Ico,restrict_Ico_eq_restrict_Ioc,
        ←ofReal_integral_eq_lintegral_ofReal (f := fun u : ℝ => x-u) (continuous_const.sub continuous_id).integrableOn_Ioc
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => sub_nonneg.mpr hu.2),
        ←intervalIntegral.integral_of_le hx,intervalIntegral.integral_sub (f := fun _ : ℝ => x) (g := fun u : ℝ => u)
          (intervalIntegrable_const) (continuous_id.intervalIntegrable ..),intervalIntegral.integral_const,integral_id]
      congr 1
      simp
      ring
    rw [lintegral_congr_ae (hp.mono fun x hx => slice x hx),
      ←ofReal_integral_eq_lintegral_ofReal (hs.div_const 2) (ae_of_all _ fun x => by positivity),integral_div]
  have hn : ∀ᵐ x ∂residualLaw μ, 0 ≤ x := by
    apply (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
    exact ae_cond_of_forall_mem hD fun z hz => sub_nonneg.mpr hz.2.le
  have he : Integrable id (residualLaw μ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable aestronglyMeasurable_id hn).mp
    simp only [id_eq]
    rw [eq]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne') ENNReal.ofReal_ne_top
  refine ⟨he,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => x) he hn] at eq
  have e := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hm.le,ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun x => sq_nonneg x) (by norm_num))] at e
  rw [e]
  ring

end LeanQueueingTheory.ContinuousTime.EquilibriumInterval
