import LeanQueueingTheory.Queue.PopulationTransform
import LeanQueueingTheory.ContinuousTime.EquilibriumInterval

/-! # The equilibrium observation age for a renewal arrival stream -/
namespace LeanQueueingTheory.Queue.GIGITail
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.ContinuousTime.EquilibriumInterval
open scoped ENNReal NNReal
noncomputable section
abbrev realGaps (U : Measure ℝ≥0) := U.map NNReal.toReal
def calendarAge (U : Measure ℝ≥0) := (joint (realGaps U)).map (fun p : ℝ × ℝ => p.1.toNNReal)

variable {U : Measure ℝ≥0} [IsProbabilityMeasure U]
private theorem realGaps_prob : IsProbabilityMeasure (realGaps U) :=
  Measure.isProbabilityMeasure_map measurable_coe_nnreal_real.aemeasurable
omit [IsProbabilityMeasure U] in
private theorem gap_law : HasLaw NNReal.toReal (realGaps U) U := ⟨measurable_coe_nnreal_real.aemeasurable,rfl⟩
omit [IsProbabilityMeasure U] in
private theorem nonneg_gap : ∀ᵐ x ∂realGaps U, 0 ≤ x :=
  (ae_map_iff measurable_coe_nnreal_real.aemeasurable measurableSet_Ici).mpr (ae_of_all _ NNReal.coe_nonneg)
omit [IsProbabilityMeasure U] in
private theorem mean_gap : (∫ x, x ∂realGaps U) = clockMean U :=
  (gap_law (U := U)).integral_comp (f := id) (by fun_prop) |>.symm

theorem calendarAge_probability (hu : Integrable NNReal.toReal U) (pos : 0 < clockMean U) :
    IsProbabilityMeasure (calendarAge U) := by
  let :=  realGaps_prob (U := U)
  have hi : Integrable id (realGaps U) :=
    (integrable_map_measure (by fun_prop) measurable_coe_nnreal_real.aemeasurable).mpr hu
  let :=  joint_isProbability (realGaps U) nonneg_gap hi (mean_gap.trans_gt pos)
  exact Measure.isProbabilityMeasure_map (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1.toNNReal)).aemeasurable

/-- Integrate over positions in each renewal gap. The length bias is
supplied by the length of the integration interval itself. -/
theorem calendarAge_integral (hu : Integrable NNReal.toReal U) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂calendarAge U) = (ENNReal.ofReal (clockMean U))⁻¹ *
      ∫⁻ g, (∫⁻ a in Ico 0 (g:ℝ), f a.toNNReal) ∂U := by
  let :=  realGaps_prob (U := U)
  have hi : Integrable id (realGaps U) :=
    (integrable_map_measure (by fun_prop) measurable_coe_nnreal_real.aemeasurable).mpr hu
  have mass := mass_eq_mean (realGaps U) nonneg_gap hi
  rw [occupation,Measure.restrict_apply_univ,mean_gap] at mass
  have mr : MeasurableSet region := (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)
  let F := fun p : ℝ × ℝ => f p.1.toNNReal
  have mF : Measurable F := hf.comp (by fun_prop)
  rw [calendarAge,lintegral_map hf (by fun_prop),joint,ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul,mass]
  congr 1
  change (∫⁻ p in region, F p ∂volume.prod (realGaps U)) = _
  rw [←lintegral_indicator mr,lintegral_prod_symm' _ (mF.indicator mr)]
  have meas := (mF.indicator mr).lintegral_prod_left' (μ := volume)
  rw [← (gap_law (U := U)).lintegral_comp meas.aemeasurable]
  apply lintegral_congr; intro g
  rw [←lintegral_indicator measurableSet_Ico]; rfl

end
end LeanQueueingTheory.Queue.GIGITail
