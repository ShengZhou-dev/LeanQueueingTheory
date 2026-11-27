import LeanQueueingTheory.ContinuousTime.ElementaryRenewal
import LeanQueueingTheory.ContinuousTime.ResidualMoment

/-! # Integrated tails as measures

A delay partitions the positive time axis into the time before and the time
after that delay. This positive-measure identity avoids subtracting infinite
measures when centering renewal count moments.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Set Real
open scoped MeasureTheory ENNReal

noncomputable def calendar : Measure ℝ := volume.restrict (Ici (0 : ℝ))
instance : SFinite calendar := inferInstanceAs (SFinite (volume.restrict (Ici (0 : ℝ))))

noncomputable def tailMeasure (ν : Measure ℝ) := volume.withDensity (survivalDensity ν)
instance (ν : Measure ℝ) : SFinite (tailMeasure ν) := inferInstanceAs (SFinite (volume.withDensity _))

theorem tailMeasure_mass (ν : Measure ℝ) (hn : ∀ᵐ x ∂ν, 0 ≤ x) :
    tailMeasure ν univ = ∫⁻ x, ENNReal.ofReal x ∂ν := by
  rw [tailMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    survivalDensity, lintegral_indicator measurableSet_Ici, restrict_Ioi_eq_restrict_Ici.symm,
    lintegral_eq_lintegral_meas_lt ν hn aemeasurable_id]
  rfl

theorem tailMeasure_nonneg (ν : Measure ℝ) : ∀ᵐ x ∂tailMeasure ν, 0 ≤ x := by
  rw [ae_iff]
  rw [show {a : ℝ | ¬0 ≤ a} = Iio 0 by ext; simp, tailMeasure]
  rw [withDensity_apply _ measurableSet_Iio, survivalDensity, lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  rw [show Ici (0:ℝ) ∩ Iio 0 = ∅ by ext; simp, Measure.restrict_empty, lintegral_zero_measure]

theorem calendar_Iic (t : ℝ) : calendar (Iic t) = ENNReal.ofReal t := by
  simp [calendar, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ici]

private theorem calendar_shift (s : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f (s+x) ∂calendar) = ∫⁻ t, (Ici s).indicator f t := by
  rw [calendar, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_add_left_eq_self (fun t => (Ici s).indicator f t) s]
  apply lintegral_congr
  intro x
  simp [indicator_apply]

theorem calendar_split_finite (ν : Measure ℝ) [IsFiniteMeasure ν] (hn : ∀ᵐ x ∂ν, 0 ≤ x) :
    ν univ • calendar = ν ∗ calendar + tailMeasure ν := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_add_measure, Measure.lintegral_conv hf]
  simp_rw [calendar_shift]
  have joint : Measurable (fun z : ℝ × ℝ => (Ici z.1).indicator f z.2) := by
    exact (hf.comp measurable_snd).indicator (measurableSet_le measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap (show AEMeasurable _ (ν.prod volume) from joint.aemeasurable)]
  have inner (t : ℝ) : (∫⁻ s, (Ici s).indicator f t ∂ν) = ν (Iic t) * f t := by
    have h (s : ℝ) : (Ici s).indicator f t = (Iic t).indicator (fun _ => f t) s := by
      simp [indicator_apply]
    simp_rw [h, lintegral_indicator_const measurableSet_Iic, mul_comm (f t)]
  simp_rw [inner]
  have hc : Measurable (fun t : ℝ => ν (Iic t)) := (show Monotone (fun t : ℝ => ν (Iic t)) from
    fun _ _ h => measure_mono (Iic_subset_Iic.mpr h)).measurable
  rw [tailMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_survivalDensity ν) hf,
    ← lintegral_add_left (show Measurable (fun y => ν (Iic y)*f y) from hc.mul hf), calendar, ← lintegral_indicator measurableSet_Ici, ← lintegral_const_mul _ (hf.indicator measurableSet_Ici)]
  apply lintegral_congr
  intro t
  change ν univ * (Ici 0).indicator f t = ν (Iic t) * f t + survivalDensity ν t * f t
  by_cases ht : t ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem ht, survivalDensity, indicator_of_mem ht, ← add_mul,
      ← compl_Iic, measure_add_measure_compl measurableSet_Iic]
  · have hz : ν (Iic t) = 0 := measure_mono_null
      (show Iic t ⊆ {x : ℝ | ¬0 ≤ x} from fun _ h hh => ht (hh.trans h)) (ae_iff.mp hn)
    simp [ht, survivalDensity, hz]

theorem calendar_split (ν : Measure ℝ) [IsProbabilityMeasure ν] (hn : ∀ᵐ x ∂ν, 0 ≤ x) :
    calendar = ν ∗ calendar + tailMeasure ν := by
  simpa using calendar_split_finite ν hn

theorem calendar_square {t : ℝ} (ht : 0 ≤ t) :
    (calendar ∗ calendar) (Iic t) = ENNReal.ofReal (t^2/2) := by
  rw [convolution_Iic]
  simp_rw [calendar_Iic]
  rw [calendar, ← lintegral_indicator measurableSet_Ici]
  have cut (x : ℝ) : (Ici 0).indicator (fun x => ENNReal.ofReal (t-x)) x =
      (Icc 0 t).indicator (fun x => ENNReal.ofReal (t-x)) x := by
    by_cases h : 0 ≤ x
    · by_cases hx : x ≤ t
      · simp [h, hx]
      · simp [h, hx, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_ge hx))]
    · simp [h]
  simp_rw [cut]
  rw [lintegral_indicator measurableSet_Icc, ← restrict_Ioc_eq_restrict_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => t-x)
      (continuous_const.sub continuous_id).integrableOn_Ioc
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => sub_nonneg.mpr h.2),
    ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable ..), intervalIntegral.integral_const, integral_id]
  congr 1
  simp
  ring

end LeanQueueingTheory.ContinuousTime.Renewal
