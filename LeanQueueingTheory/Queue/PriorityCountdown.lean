import LeanQueueingTheory.Queue.ThresholdWaiting
import LeanQueueingTheory.Queue.RenewalService
import LeanQueueingTheory.Queue.PrioritySnapshot

/-! # Work ahead of a tagged customer at higher-priority arrivals

Between consecutive arrivals the server consumes the smaller of the remaining
eligible work and the gap. An arrival overtakes the tag exactly while that
work has not cleared. This accounting applies to total work independently of
the order in which the eligible customers themselves receive service.
-/
namespace LeanQueueingTheory.Queue.Priority.Countdown
open MeasureTheory ProbabilityTheory Set ThresholdPolicy Probability
open scoped NNReal ENNReal
noncomputable def overtaking (v g b : ℝ≥0) := if g<v then b else 0
noncomputable def next (v g b : ℝ≥0) := if g<v then v-g+b else 0

theorem step (v g b : ℝ≥0) : next v g b+min v g=v+overtaking v g b := by
  by_cases h : g<v
  · simp only [next,overtaking,if_pos h,min_eq_right h.le,add_right_comm,tsub_add_cancel_of_le h.le]
  · simp [next,overtaking,h,min_eq_left (not_lt.mp h)]

theorem crossing {r : ℝ} (hr : 0<r) (v : ℝ≥0) :
    (exponentialGap r).real (Iio v)=r*∫ g : ℝ≥0,((min v g:ℝ≥0):ℝ) ∂exponentialGap r := by
  let := isProbabilityMeasure_expMeasure hr
  let : NullSingletonClass (expMeasure r) := inferInstanceAs (NullSingletonClass (volume.withDensity (exponentialPDF r)))
  have map : HasLaw Real.toNNReal (exponentialGap r) (expMeasure r) := ⟨by fun_prop,rfl⟩
  have cdf : (exponentialGap r).real (Iio v)=(expMeasure r).real (Iio (v:ℝ)) := by
    rw [exponentialGap,map_measureReal_apply (by fun_prop) measurableSet_Iio]
    apply measureReal_congr
    filter_upwards [gap_nonneg hr] with x hx
    exact propext (Real.toNNReal_lt_iff_lt_coe hx)
  have minEq : (∫ g : ℝ≥0,((min v g:ℝ≥0):ℝ) ∂exponentialGap r)=∫ x,min (v:ℝ) (max 0 x) ∂expMeasure r := by
    rw [←map.integral_comp (f := fun g : ℝ≥0 => ((min v g:ℝ≥0):ℝ)) (by fun_prop)]
    simp [Real.coe_toNNReal',max_comm]
  rw [cdf,measureReal_congr (Iio_ae_eq_Iic (μ := expMeasure r)),show Iic (v:ℝ)=(Ioi (v:ℝ))ᶜ from compl_Ioi.symm,
    probReal_compl_eq_one_sub measurableSet_Ioi,minEq,RenewalService.occupation_min hr v.coe_nonneg,RenewalService.occupation_eq hr v.coe_nonneg]

private theorem gap_integral {r : ℝ} (hr : 0<r) (v : ℝ≥0) :
    exponentialGap r (Iio v)=ENNReal.ofReal r*∫⁻ g : ℝ≥0,((min v g:ℝ≥0):ℝ≥0∞) ∂exponentialGap r := by
  let := isProbabilityMeasure_expMeasure hr
  let : IsProbabilityMeasure (exponentialGap r) := Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable Real.toNNReal (expMeasure r))
  have hi : Integrable (fun g : ℝ≥0 => ((min v g:ℝ≥0):ℝ)) (exponentialGap r) :=
    Integrable.of_bound (by fun_prop) (v:ℝ) (ae_of_all _ fun g => by simp [abs_of_nonneg,Real.norm_eq_abs])
  rw [←ofReal_measureReal,crossing hr,ENNReal.ofReal_mul hr.le,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun g => (min v g).coe_nonneg)]
  simp only [ENNReal.ofReal_coe_nnreal]

theorem reward {r : ℝ} (hr : 0<r) (B : Measure ℝ≥0) [IsProbabilityMeasure B] (v : ℝ≥0) :
    (∫⁻ z : ℝ≥0 × ℝ≥0,(overtaking v z.1 z.2:ℝ≥0∞) ∂(exponentialGap r).prod B)=
    (ENNReal.ofReal r*massMean B)*(∫⁻ z : ℝ≥0 × ℝ≥0,((min v z.1:ℝ≥0):ℝ≥0∞) ∂(exponentialGap r).prod B) := by
  let := isProbabilityMeasure_expMeasure hr
  let : IsProbabilityMeasure (exponentialGap r) := Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable Real.toNNReal (expMeasure r))
  have item (z : ℝ≥0 × ℝ≥0) : (overtaking v z.1 z.2:ℝ≥0∞)=((Iio v) ×ˢ univ).indicator (fun z : ℝ≥0 × ℝ≥0 => (z.2:ℝ≥0∞)) z := by
    by_cases h : z.1<v <;> simp [overtaking,indicator,h]
  simp_rw [item]
  rw [lintegral_indicator (measurableSet_Iio.prod MeasurableSet.univ),←Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod _ (by fun_prop)]
  change (∫⁻ _ in Iio v,massMean B ∂exponentialGap r)=_
  rw [lintegral_const,Measure.restrict_apply_univ,gap_integral hr,lintegral_prod _ (by fun_prop)]
  simp [mul_left_comm,mul_assoc]

end LeanQueueingTheory.Queue.Priority.Countdown
