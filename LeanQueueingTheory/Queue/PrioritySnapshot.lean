import LeanQueueingTheory.Queue.PriorityOccupation
import LeanQueueingTheory.Queue.ArrivalWorkload
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Work in a stationary multiclass queue at a fixed observation time -/
namespace LeanQueueingTheory.Queue.Priority
open MeasureTheory ProbabilityTheory Set ContinuousTime.StationaryLittle
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

noncomputable def moment (U : Measure ℝ≥0) := ∫ x : ℝ≥0,(x:ℝ) ∂U
noncomputable def secondMoment (U : Measure ℝ≥0) := ∫ x : ℝ≥0,(x:ℝ)^2 ∂U
noncomputable def massMean (U : Measure ℝ≥0) := ∫⁻ x : ℝ≥0,(x:ℝ≥0∞) ∂U
noncomputable def halfSquare (U : Measure ℝ≥0) := ∫⁻ x : ℝ≥0,ENNReal.ofReal ((x:ℝ)^2/2) ∂U

theorem massMean_real (U : Measure ℝ≥0) : (massMean U).toReal=moment U :=
  (integral_toReal (μ := U) (f := fun x : ℝ≥0 => (x:ℝ≥0∞)) (by fun_prop) (ae_of_all _ fun _ => ENNReal.coe_lt_top)).symm

theorem halfSquare_real (U : Measure ℝ≥0) : (halfSquare U).toReal=secondMoment U/2 := by
  have e:=integral_toReal (μ := U) (f := fun x : ℝ≥0 => ENNReal.ofReal ((x:ℝ)^2/2)) (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
  simp only [fun x : ℝ≥0 => ENNReal.toReal_ofReal (by positivity : 0≤(x:ℝ)^2/2)] at e
  simpa [halfSquare,secondMoment,integral_div] using e.symm

/-- Sample-wise marked customer counts. The mark intensity factors for
policies which are blind to the tagged customer's own service until start. -/
structure Records (P : Measure Ω) (ι : Type*) where
  customers : ι → Kernel Ω Customer
  rate : ι → ℝ≥0
  wait : ι → Measure ℝ≥0
  service : ι → Measure ℝ≥0
  prob_wait : ∀ j,IsProbabilityMeasure (wait j)
  prob_service : ∀ j,IsProbabilityMeasure (service j)
  finite_arrivals : ∀ j,IsLocallyFiniteMeasure (customers j ∘ₘ P).fst
  stationary : ∀ j,Stationary (customers j ∘ₘ P)
  marks : ∀ j,markIntensity (customers j ∘ₘ P)=(rate j:ℝ≥0∞) • (wait j).prod (service j)

variable {P : Measure Ω} (C : Records P ι)
namespace Records
attribute [instance] prob_wait prob_service finite_arrivals

noncomputable def ahead (classes included : Finset ι) (w : Ω) :=
  (∑ i ∈ classes,∫⁻ z,residualWork 0 z ∂C.customers i w)+(∑ i ∈ included,∫⁻ z,waitingWork 0 z ∂C.customers i w)

theorem ahead_meas (classes included : Finset ι) : Measurable (C.ahead classes included) := by
  have mr : Measurable (residualWork 0) := (by fun_prop : Measurable (fun z : Customer => ENNReal.ofReal (z.1-(0-(z.2.1:ℝ)-(z.2.2:ℝ))))).indicator (serving_meas 0)
  have mw : Measurable (waitingWork 0) := (by fun_prop : Measurable (fun z : Customer => (z.2.2:ℝ≥0∞))).indicator (waiting_meas 0)
  exact (Finset.measurable_fun_sum _ (fun i _ => (Measure.measurable_lintegral mr).comp (C.customers i).measurable)).add
    (Finset.measurable_fun_sum _ (fun i _ => (Measure.measurable_lintegral mw).comp (C.customers i).measurable))

theorem ahead_mean (classes included : Finset ι) :
    (∫⁻ w,C.ahead classes included w ∂P)=
      (∑ i ∈ classes,(C.rate i:ℝ≥0∞)*halfSquare (C.service i))+
      ∑ i ∈ included,(C.rate i:ℝ≥0∞)*massMean (C.wait i)*massMean (C.service i) := by
  have mr : Measurable (residualWork 0) := (by fun_prop : Measurable (fun z : Customer => ENNReal.ofReal (z.1-(0-(z.2.1:ℝ)-(z.2.2:ℝ))))).indicator (serving_meas 0)
  have mw : Measurable (waitingWork 0) := (by fun_prop : Measurable (fun z : Customer => (z.2.2:ℝ≥0∞))).indicator (waiting_meas 0)
  have hr (i : ι) : Measurable (fun w => ∫⁻ z,residualWork 0 z ∂C.customers i w) := (Measure.measurable_lintegral mr).comp (C.customers i).measurable
  have hw (i : ι) : Measurable (fun w => ∫⁻ z,waitingWork 0 z ∂C.customers i w) := (Measure.measurable_lintegral mw).comp (C.customers i).measurable
  simp only [ahead,lintegral_add_left (Finset.measurable_fun_sum _ (fun i _ => hr i)),lintegral_finsetSum _ (fun i _ => hr i),
    lintegral_finsetSum _ (fun i _ => hw i)]
  have unit (i : ι) := class_occupation (C.customers i ∘ₘ P) (C.stationary i) (C.wait i) (C.service i) (C.rate i) (C.marks i) 0
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => (Measure.lintegral_bind (C.customers i).aemeasurable mr.aemeasurable).symm.trans (unit i).2)
  · exact Finset.sum_congr rfl (fun i _ => (Measure.lintegral_bind (C.customers i).aemeasurable mw.aemeasurable).symm.trans (unit i).1)

noncomputable def intensity (i : ι) : ℝ := C.rate i*moment (C.service i)
noncomputable def residual (classes : Finset ι) := ∑ i ∈ classes,(C.rate i:ℝ)*(secondMoment (C.service i)/2)

theorem ahead_real (classes included : Finset ι) (U : Measure ℝ≥0)
    (law : HasLaw (C.ahead classes included) (U.map ((↑) : ℝ≥0 → ℝ≥0∞)) P)
    (hi : Integrable (fun u : ℝ≥0 => (u:ℝ)) U) :
    moment U=C.residual classes+∑ i ∈ included,C.intensity i*moment (C.wait i) := by
  have val : (∫⁻ w,C.ahead classes included w ∂P)=massMean U := by
    have l:=law.lintegral_comp (f := id) measurable_id.aemeasurable
    rw [lintegral_map measurable_id (by fun_prop : Measurable ((↑) : ℝ≥0 → ℝ≥0∞))] at l; exact l
  have nn:=ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => x.coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal] at nn
  have finite : massMean U≠⊤ := nn.symm.trans_ne ENNReal.ofReal_ne_top
  rw [C.ahead_mean] at val
  let A (i : ι):=(C.rate i:ℝ≥0∞)*halfSquare (C.service i)
  let B (i : ι):=(C.rate i:ℝ≥0∞)*massMean (C.wait i)*massMean (C.service i)
  change (∑ i ∈ classes,A i)+(∑ i ∈ included,B i)=massMean U at val
  have fin := ENNReal.add_ne_top.mp (val.trans_ne finite)
  have real:=congrArg ENNReal.toReal val
  rw [ENNReal.toReal_add fin.1 fin.2,ENNReal.toReal_sum (ENNReal.sum_ne_top.mp fin.1),
    ENNReal.toReal_sum (ENNReal.sum_ne_top.mp fin.2),massMean_real] at real
  simpa only [A,B,intensity,residual,ENNReal.toReal_mul,ENNReal.coe_toReal,halfSquare_real,massMean_real,mul_right_comm] using real.symm

end Records
end LeanQueueingTheory.Queue.Priority
