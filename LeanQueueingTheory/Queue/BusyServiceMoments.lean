import LeanQueueingTheory.Queue.BusyMomentEquation
import LeanQueueingTheory.Queue.BusyServiceConvolution

/-! # Mean and variance of the actual M/G/1 busy period -/
namespace LeanQueueingTheory.Queue.BusyService
open MeasureTheory ProbabilityTheory Probability.Discount
open scoped NNReal

variable (B : Measure ℝ≥0) [IsProbabilityMeasure B] (r : ℝ≥0)
  (hm : Integrable (fun x : ℝ≥0 => (x:ℝ)) B) (stable : (r:ℝ)*(∫ x : ℝ≥0,(x:ℝ) ∂B)<1)
include hm stable
private theorem equation (q : ℝ) (hq : 0<q) :
    lst (busyLaw B r 1) q=lst B (q+(r:ℝ)*(1-lst (busyLaw B r 1) q)) := by
  let s:ℝ≥0:=⟨q,hq.le⟩
  have val : lst (busyLaw B r 1) q=transform (marks B r) s 1 := by
    rw [lst,busyLaw,integral_map (measurable_duration _).aemeasurable (by fun_prop)]; rfl
  rw [val,lst]
  have e := (transforms B r hm stable s).1
  have coef : q+(r:ℝ)*(1-transform (marks B r) s 1)=(s:ℝ)+r-r*transform (marks B r) s 1 := by change q+_ = q+_-_; ring
  rw [coef]; exact e

theorem busy_mean :
    let D:=busyLaw B r 1
    Integrable (fun t : ℝ≥0 => (t:ℝ)) D ∧
      (∫ t : ℝ≥0,(t:ℝ) ∂D)=(∫ t : ℝ≥0,(t:ℝ) ∂B)/(1-(r:ℝ)*(∫ t : ℝ≥0,(t:ℝ) ∂B)) :=
  mean_from_transform B _ r (equation B r hm stable) hm stable

theorem busy_variance (h2 : Integrable (fun t : ℝ≥0 => (t:ℝ)^2) B) :
    let D:=busyLaw B r 1
    let h:=∫ t : ℝ≥0,(t:ℝ) ∂B
    let ρ:=(r:ℝ)*h
    Integrable (fun t : ℝ≥0 => (t:ℝ)^2) D ∧
      variance NNReal.toReal D=(variance NNReal.toReal B+ρ*h^2)/(1-ρ)^3 := by
  intro D h ρ
  obtain ⟨int,m2⟩:=second_from_transform B D r (equation B r hm stable) hm stable h2
  have lv (U : Measure ℝ≥0) [IsProbabilityMeasure U] (sqr : Integrable (fun t : ℝ≥0 => (t:ℝ)^2) U) :
      variance NNReal.toReal U=(∫ t : ℝ≥0,(t:ℝ)^2 ∂U)-(∫ t : ℝ≥0,(t:ℝ) ∂U)^2 :=
    variance_eq_sub ((memLp_two_iff_integrable_sq NNReal.continuous_coe.measurable.aestronglyMeasurable).mpr sqr)
  refine ⟨int,?_⟩
  rw [lv D int,lv B h2,m2,(busy_mean B r hm stable).2]
  dsimp only [h,ρ]; field_simp [(sub_pos.mpr stable).ne']; ring

end LeanQueueingTheory.Queue.BusyService
