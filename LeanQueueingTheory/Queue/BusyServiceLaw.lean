import LeanQueueingTheory.Queue.BusyServiceTransform
import LeanQueueingTheory.Probability.LaplaceUniqueness

/-! # Actual service marks and the M/G/1 busy-period equation -/
namespace LeanQueueingTheory.Queue.BusyService
open MeasureTheory ProbabilityTheory Set Probability.Randomization ContinuousTime
open Probability.Exponential PoissonArrival
open scoped NNReal ENNReal

variable (B : Measure ℝ≥0) [IsProbabilityMeasure B] (r : ℝ≥0)
noncomputable abbrev marks := B ⊗ₘ arrivals r

theorem service_mark (S : ServiceEpoch.Stream r) (hr : 0 < r) (n : ℕ) :
    HasLaw (fun p : ℝ≥0 × Gaps => ((p.1,S.count n p),S.future n p))
      ((marks B r).prod (gapLaw r)) (B.prod (gapLaw r)) := by
  let := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  let : IsProbabilityMeasure (gapLaw (r:ℝ)) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let X := fun p : ℝ≥0 × Gaps => ((p.1,S.count n p),S.future n p)
  have meas : Measurable X := (measurable_fst.prodMk (S.count_meas n)).prodMk (S.future_meas n)
  refine ⟨meas.aemeasurable,Measure.ext_prod (fun {U D} hU hD => ?_)⟩
  change (B.prod (gapLaw (r:ℝ))).map X (U ×ˢ D)=_
  rw [Measure.map_apply meas (hU.prod hD),Measure.prod_apply (meas (hU.prod hD)),Measure.prod_prod,Measure.compProd_apply hU]
  have slice (t : ℝ≥0) : gapLaw r (Prod.mk t ⁻¹' (X ⁻¹' (U ×ˢ D)))=(arrivals r t (Prod.mk t ⁻¹' U))*gapLaw r D := by
    have fresh:=restart_law_indep (NNReal.coe_pos.mpr hr) S.epochs S.measurable S.times t.coe_nonneg
    have both:=fresh.2.hasLaw_prod (S.poisson.count_law t) fresh.1
    have law:=both.comp (ServiceEpoch.ready_law hr n)
    have sectionU : MeasurableSet (Prod.mk t ⁻¹' U) := (measurable_const.prodMk measurable_id) hU
    exact (law.measure_eq (p := fun u => u∈(Prod.mk t ⁻¹' U) ×ˢ D) (sectionU.prod hD)).trans (Measure.prod_prod _ _)
  simp_rw [slice]; exact lintegral_mul_const _ (Kernel.measurable_kernel_prodMk_left hU)

theorem drift_condition (hm : Integrable (fun t : ℝ≥0 => (t:ℝ)) B) (stable : (r:ℝ)*(∫ t : ℝ≥0,(t:ℝ) ∂B)<1) :
    Integrable drift (marks B r) ∧ (∫ a,drift a ∂marks B r)<0 := by
  have marg : HasLaw Prod.snd (arrivals r ∘ₘ B) (marks B r) := ⟨measurable_snd.aemeasurable,Measure.snd_compProd ..⟩
  have hi := (marg.measurePreserving measurable_snd).integrable_comp_of_integrable (integrable_service_count B r hm)
  change Integrable (fun a : Mark => (a.2:ℝ)) (marks B r) at hi
  refine ⟨hi.sub (integrable_const 1),?_⟩
  change (∫ a : Mark,(a.2:ℝ)-1 ∂marks B r)<0
  rw [integral_sub hi (integrable_const 1),integral_const,probReal_univ,one_smul]
  have eq:=marg.integral_comp (f := fun n : ℕ => (n:ℝ)) Measurable.of_discrete.aestronglyMeasurable
  change (∫ a : Mark,(a.2:ℝ) ∂marks B r)=_ at eq
  rw [eq,service_count_mean B r hm]; linarith

theorem transforms (hm : Integrable (fun t : ℝ≥0 => (t:ℝ)) B) (stable : (r:ℝ)*(∫ t : ℝ≥0,(t:ℝ) ∂B)<1) (s : ℝ≥0) :
    let β := transform (marks B r) s 1
    β=(∫ b : ℝ≥0,Real.exp (-((s:ℝ)+r-r*β)*b) ∂B) ∧ ∀ i,transform (marks B r) s i=β^i := by
  intro β
  obtain ⟨int,neg⟩:=drift_condition B r hm stable
  obtain ⟨fix,powers⟩:=busy_powers (marks B r) s int neg
  have range : β∈Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg fun _ => (Real.exp_pos _).le,?_⟩
    apply (le_abs_self _).trans
    have bound (w : Path) : ‖Real.exp (-(s:ℝ)*duration 1 w)‖≤1 := by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.coe_nonneg) (duration 1 w).coe_nonneg)
    simpa [β,transform,Real.norm_eq_abs] using (norm_integral_le_of_norm_le_const (ae_of_all (inputs (marks B r)) bound))
  have hi : Integrable (fun a : Mark => weight s β a.swap) (marks B r) :=
    Integrable.of_bound ((weight_meas s β).comp measurable_swap).aestronglyMeasurable 1
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs,abs_of_nonneg (weight_range s range _).1]; exact (weight_range s range _).2)
  refine ⟨fix.symm.trans ?_,powers⟩
  change (∫ a : Mark,weight s β a.swap ∂marks B r)=_
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae; apply ae_of_all; intro b
  change (∫ n : ℕ,Real.exp (-(s:ℝ)*b)*β^n ∂poissonMeasure (r*b))=_
  rw [integral_const_mul,poisson_pgf,←Real.exp_add,NNReal.coe_mul]; congr 1; ring

end LeanQueueingTheory.Queue.BusyService
