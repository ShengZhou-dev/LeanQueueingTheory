import LeanQueueingTheory.Probability.DiscountAverages
import LeanQueueingTheory.Probability.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Workload after an independent exponential interarrival gap -/
namespace LeanQueueingTheory.Queue.PoissonDrain
open MeasureTheory ProbabilityTheory Set Real Probability Probability.Discount
open scoped NNReal ENNReal Topology

noncomputable def remaining (v : ℝ≥0) (a : ℝ) : ℝ≥0 := ((v:ℝ)-a).toNNReal

/-- An undivided identity valid also when the discount is the arrival rate. -/
theorem gap_transform {r : ℝ} (hr : 0<r) (s : ℝ) (v : ℝ≥0) :
    (r-s)*(∫ a : ℝ,exp (-s*(remaining v a:ℝ)) ∂expMeasure r)=r*exp (-s*v)-s*exp (-r*v) := by
  let f (a : ℝ):=exp (-s*(remaining v a:ℝ))*exp (-(r*a))
  let g (a : ℝ):=exp (-s*((v:ℝ)-a)-r*a)
  have cf : Continuous f := by unfold f remaining; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have small (a : ℝ) (h : a∈Ioc 0 (v:ℝ)) : f a=g a := by
    unfold f g remaining; rw [Real.coe_toNNReal _ (sub_nonneg.mpr h.2),←exp_add]; rfl
  have large (a : ℝ) (h : a∈Ioi (v:ℝ)) : f a=exp (-r*a) := by
    have z : remaining v a=0 := Real.toNNReal_of_nonpos (sub_nonpos.mpr (le_of_lt h))
    simp [f,z]
  have tail := setIntegral_congr_fun (μ := volume) measurableSet_Ioi large
  have integrable_tail : IntegrableOn f (Ioi (v:ℝ)) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) _).congr_fun
    (fun a h => (large a h).symm) measurableSet_Ioi
  have parts : (∫ a in Ioi 0,f a)=(∫ a in (0:ℝ)..(v:ℝ),g a)-exp (-r*v)/(-r) := by
    rw [←Ioc_union_Ioi_eq_Ioi v.coe_nonneg,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi cf.integrableOn_Ioc integrable_tail,
      setIntegral_congr_fun measurableSet_Ioc small,tail,integral_exp_mul_Ioi (neg_lt_zero.mpr hr),intervalIntegral.integral_of_le v.coe_nonneg]
    ring
  have der (a : ℝ) : HasDerivAt g ((s-r)*g a) a := by
    convert! (((((hasDerivAt_id a).const_sub (v:ℝ)).const_mul (-s)).sub ((hasDerivAt_id a).const_mul r)).exp) using 1
    dsimp [g]; ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (v:ℝ)) (fun t _ => der t) ((continuous_const.mul cg).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at eq
  simp only [g,sub_self,mul_zero,zero_sub,sub_zero,←neg_mul] at eq
  rw [Exponential.integral_eq hr]
  change (r-s)*(r*∫ a in Ioi 0,f a)=_
  let I:=∫ a in (0:ℝ)..(v:ℝ),g a
  change (s-r)*I=exp (-r*v)-exp (-s*v) at eq
  rw [parts]
  change (r-s)*(r*(I-exp (-r*v)/(-r)))=_
  rw [show r*(I-exp (-r*v)/(-r))=r*I+exp (-r*v) by field_simp [hr.ne']; ring]
  linear_combination -r*eq

/-- A Poisson-arrival epoch sees the same law as the occupation in its
preceding interarrival interval. The state may follow any measurable path
between arrivals, independent of the next gap. -/
theorem observation {r : ℝ} (hr : 0<r) {E : Type*} [MeasurableSpace E] (f : ℝ → E) (mf : Measurable f)
    (D : Set E) (hD : MeasurableSet D) :
    (expMeasure r) (f ⁻¹' D)=ENNReal.ofReal r*
      ∫⁻ a : ℝ,∫⁻ u in Ioc 0 a,D.indicator (fun _ => (1:ℝ≥0∞)) (f u) ∂volume ∂expMeasure r := by
  let := isProbabilityMeasure_expMeasure hr
  let h (u : ℝ):=D.indicator (fun _ => (1:ℝ≥0∞)) (f u)
  have mh : Measurable h := (measurable_const.indicator hD).comp mf
  have swap : (∫⁻ a : ℝ,∫⁻ u in Ioc 0 a,h u ∂volume ∂expMeasure r)=∫⁻ u in Ioi 0,h u*(expMeasure r) (Ici u) := by
    let S:Set (ℝ × ℝ):={z | 0<z.2 ∧ z.2≤z.1}
    have mS:MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
    let F:=S.indicator (fun z : ℝ × ℝ => h z.2)
    have eq (a : ℝ) : (∫⁻ u : ℝ,F (a,u))=∫⁻ u in Ioc 0 a,h u := lintegral_indicator measurableSet_Ioc _
    have rev (u : ℝ) : (∫⁻ a,F (a,u) ∂expMeasure r)=(Ioi (0:ℝ)).indicator (fun u => h u*(expMeasure r) (Ici u)) u := by
      by_cases hu : 0<u
      · rw [indicator_of_mem (show u∈Ioi (0:ℝ) from hu)]
        have e (a : ℝ) : F (a,u)=(Ici u).indicator (fun _ => h u) a := by simp [F,S,indicator,hu]
        simp [e,lintegral_indicator measurableSet_Ici]
      · have e (a : ℝ) : F (a,u)=0 := by simp [F,S,hu]
        simp [e,indicator_of_notMem (show u∉Ioi 0 from hu)]
    simp_rw [←eq]
    rw [lintegral_lintegral_swap (f := fun a u => F (a,u)) ((mh.comp measurable_snd).indicator mS).aemeasurable]
    simp only [rev,lintegral_indicator measurableSet_Ioi]
  change expMeasure r (f ⁻¹' D)=ENNReal.ofReal r*(∫⁻ a : ℝ,∫⁻ u in Ioc 0 a,h u ∂volume ∂expMeasure r)
  rw [swap]
  have tail (u : ℝ) (hu : u∈Ioi (0:ℝ)) : (expMeasure r) (Ici u)=ENNReal.ofReal (exp (-r*u)) := by
    let : NullSingletonClass (expMeasure r) := inferInstanceAs (NullSingletonClass (volume.withDensity (exponentialPDF r)))
    rw [measure_congr (Ioi_ae_eq_Ici (μ := expMeasure r)).symm,←ofReal_measureReal,Exponential.survival hr (le_of_lt hu),neg_mul]
  have lhs : expMeasure r (f ⁻¹' D)=∫⁻ u,h u ∂expMeasure r := (lintegral_indicator_one (mf hD)).symm
  rw [lhs]; change (∫⁻ u,h u ∂volume.withDensity (exponentialPDF r))=_
  have mp : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume mp mh]
  have mt : Measurable (fun u : ℝ => expMeasure r (Ici u)) := Antitone.measurable (fun _ _ le => measure_mono (Ici_subset_Ici.mpr le))
  have mhp : Measurable (fun u => h u*(expMeasure r) (Ici u)) := mh.mul mt
  rw [←lintegral_const_mul _ mhp,←lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with u h0
  change exponentialPDF r u*h u=(Ioi (0:ℝ)).indicator (fun u => ENNReal.ofReal r*(h u*(expMeasure r) (Ici u))) u
  by_cases hu : 0<u
  · rw [indicator_of_mem (show u∈Ioi (0:ℝ) from hu),tail u hu,exponentialPDF_of_nonneg hu.le,ENNReal.ofReal_mul hr.le,neg_mul]; ac_rfl
  · rw [indicator_of_notMem (show u∉Ioi 0 from hu),exponentialPDF_of_neg (lt_of_le_of_ne (not_lt.mp hu) h0),zero_mul]

end LeanQueueingTheory.Queue.PoissonDrain
