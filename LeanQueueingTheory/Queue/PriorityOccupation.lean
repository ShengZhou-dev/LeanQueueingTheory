import LeanQueueingTheory.ContinuousTime.StationaryLittle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Waiting work and residual service in a stationary nonpreemptive queue

A customer is marked by its actual time until service and its service duration.
Integration over its possible arrival times gives a rectangle for the work
waiting in queue and a triangle for the service still in progress. The latter
identity does not require independence between waiting time and duration.
-/
namespace LeanQueueingTheory.Queue.Priority
open MeasureTheory Set ContinuousTime.StationaryLittle
open scoped ENNReal NNReal

abbrev Customer := ℝ × (ℝ≥0 × ℝ≥0)
def waiting (t : ℝ) : Set Customer := {z | t-(z.2.1:ℝ)<z.1 ∧ z.1≤t}
def serving (t : ℝ) : Set Customer := {z | t-(z.2.1:ℝ)-(z.2.2:ℝ)<z.1 ∧ z.1≤t-(z.2.1:ℝ)}

noncomputable def waitingWork (t : ℝ) := (waiting t).indicator (fun z : Customer => (z.2.2:ℝ≥0∞))
noncomputable def residualWork (t : ℝ) := (serving t).indicator
  (fun z : Customer => ENNReal.ofReal (z.1-(t-(z.2.1:ℝ)-(z.2.2:ℝ))))

theorem waiting_meas (t : ℝ) : MeasurableSet (waiting t) :=
  (measurableSet_lt (by fun_prop) measurable_fst).inter (measurableSet_le measurable_fst measurable_const)
theorem serving_meas (t : ℝ) : MeasurableSet (serving t) :=
  (measurableSet_lt (by fun_prop) measurable_fst).inter (measurableSet_le measurable_fst (by fun_prop))

theorem waiting_area (t : ℝ) (v : ℝ≥0 × ℝ≥0) : (∫⁻ a : ℝ,waitingWork t (a,v))=(v.1:ℝ≥0∞)*v.2 := by
  have eq (a : ℝ) : waitingWork t (a,v)=(Ioc (t-(v.1:ℝ)) t).indicator (fun _ => (v.2:ℝ≥0∞)) a := by rfl
  simp [eq,lintegral_indicator measurableSet_Ioc,Real.volume_Ioc,mul_comm]

theorem residual_area (t : ℝ) (v : ℝ≥0 × ℝ≥0) :
    (∫⁻ a : ℝ,residualWork t (a,v))=ENNReal.ofReal ((v.2:ℝ)^2/2) := by
  let b:ℝ:=v.2; let y:=t-(v.1:ℝ); let x:=y-b
  have xy : x≤y := sub_le_self y v.2.coe_nonneg
  have eq (a : ℝ) : residualWork t (a,v)=(Ioc x y).indicator (fun a => ENNReal.ofReal (a-x)) a := rfl
  simp_rw [eq]
  rw [lintegral_indicator measurableSet_Ioc,←ofReal_integral_eq_lintegral_ofReal (f := fun a : ℝ => a-x) (continuous_id.sub continuous_const).integrableOn_Ioc
    ((ae_restrict_mem measurableSet_Ioc).mono fun a h => sub_nonneg.mpr h.1.le),←intervalIntegral.integral_of_le xy,
    intervalIntegral.integral_sub (f := fun u : ℝ => u) (g := fun _ : ℝ => x) (continuous_id.intervalIntegrable ..) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const]
  congr 1; dsimp [x,y,b]; ring

variable (M : Measure Customer) [IsLocallyFiniteMeasure M.fst] (stat : Stationary M)

include stat in
theorem occupation (t : ℝ) [IsFiniteMeasure (markIntensity M)] :
    (∫⁻ z,waitingWork t z ∂M)=∫⁻ v : ℝ≥0 × ℝ≥0,(v.1:ℝ≥0∞)*v.2 ∂markIntensity M ∧
    (∫⁻ z,residualWork t z ∂M)=∫⁻ v : ℝ≥0 × ℝ≥0,ENNReal.ofReal ((v.2:ℝ)^2/2) ∂markIntensity M := by
  have H (f : Customer → ℝ≥0∞) (hm : Measurable f) :
      (∫⁻ z,f z ∂M)=∫⁻ v,∫⁻ a : ℝ,f (a,v) ∂volume ∂markIntensity M := by
    conv_lhs => rw [factor M stat]
    exact lintegral_prod_symm' _ hm
  constructor
  · rw [H (waitingWork t) ((by fun_prop : Measurable (fun z : Customer => (z.2.2:ℝ≥0∞))).indicator (waiting_meas t))]
    simp only [waiting_area]
  · rw [H (residualWork t) ((by fun_prop : Measurable (fun z : Customer => ENNReal.ofReal (z.1-(t-(z.2.1:ℝ)-(z.2.2:ℝ))))).indicator (serving_meas t))]
    simp only [residual_area]

include stat in
theorem class_occupation (W B : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure B]
    (rate : ℝ≥0) (blind : markIntensity M=(rate:ℝ≥0∞) • W.prod B) (t : ℝ) :
    (∫⁻ z,waitingWork t z ∂M)=(rate:ℝ≥0∞)*(∫⁻ w : ℝ≥0,(w:ℝ≥0∞) ∂W)*(∫⁻ b : ℝ≥0,(b:ℝ≥0∞) ∂B) ∧
    (∫⁻ z,residualWork t z ∂M)=(rate:ℝ≥0∞)*(∫⁻ b : ℝ≥0,ENNReal.ofReal ((b:ℝ)^2/2) ∂B) := by
  let : IsFiniteMeasure (markIntensity M) := ⟨by rw [blind,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]; exact ENNReal.coe_lt_top⟩
  obtain ⟨a,b⟩:=occupation M stat t
  rw [blind,lintegral_smul_measure,smul_eq_mul,lintegral_prod _ (by fun_prop)] at a b
  simp only [lintegral_const_mul _ (by fun_prop : Measurable (fun b : ℝ≥0 => (b:ℝ≥0∞))),
    lintegral_mul_const _ (by fun_prop : Measurable (fun w : ℝ≥0 => (w:ℝ≥0∞))),lintegral_const,measure_univ,mul_one] at a b
  exact ⟨a.trans (mul_assoc ..).symm,b⟩

end LeanQueueingTheory.Queue.Priority
