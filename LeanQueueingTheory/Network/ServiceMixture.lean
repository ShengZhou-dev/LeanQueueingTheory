import LeanQueueingTheory.Network.ServiceZero
import LeanQueueingTheory.ContinuousTime.RenewalTailMoments
import Mathlib.Probability.Kernel.Invariance

/-! # Mixing the service boxes over independent workload distributions -/
namespace LeanQueueingTheory.Network.ServiceBox
open MeasureTheory Set ProbabilityTheory
open LeanQueueingTheory.ContinuousTime.Renewal
open scoped ENNReal

section Product
variable {I : Type*} [Fintype I]
variable (μ ν : I → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
variable (D : I → Set (ℝ × ℝ)) (mD : ∀ i, MeasurableSet (D i))
variable (g : I → ℝ × ℝ → ℝ) (mg : ∀ i, Measurable (g i))

include mD mg

/-- Finite independent interval marks may be integrated either before or
after sampling all the workload lengths. -/
theorem mix_slots [∀ i, SigmaFinite ((((μ i).prod (ν i)).restrict (D i)).map (g i))]
    {f : (I → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ L, (∫⁻ a, {a : I → ℝ | ∀ i, (L i,a i) ∈ D i}.indicator
      (fun a => f (fun i => g i (L i,a i))) a ∂Measure.pi ν) ∂Measure.pi μ) =
      ∫⁻ x, f x ∂Measure.pi (fun i => (((μ i).prod (ν i)).restrict (D i)).map (g i)) := by
  let A := univ.pi D
  let F := A.indicator (fun x : I → ℝ × ℝ => f (fun i => g i (x i)))
  have measA : MeasurableSet A := MeasurableSet.univ_pi mD
  have mF : Measurable F := (hf.comp (measurable_pi_lambda _ fun i => (mg i).comp (measurable_pi_apply i))).indicator measA
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I
  have P := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I μ ν
  have m : Measurable (fun p : (I → ℝ) × (I → ℝ) => F (e.symm p)) := mF.comp e.symm.measurable
  have coord (L a : I → ℝ) : {a : I → ℝ | ∀ i, (L i,a i) ∈ D i}.indicator
      (fun a => f (fun i => g i (L i,a i))) a = F (e.symm (L,a)) := by
    by_cases h : ∀ i, (L i,a i) ∈ D i
    · rw [indicator_of_mem (show a ∈ {a : I → ℝ | ∀ i, (L i,a i) ∈ D i} from h),show F (e.symm (L,a)) = _ from indicator_of_mem
        (show e.symm (L,a) ∈ A from fun i _ => h i) _]
      rfl
    · rw [indicator_of_notMem (show a ∉ {a : I → ℝ | ∀ i, (L i,a i) ∈ D i} from h),show F (e.symm (L,a)) = _ from indicator_of_notMem
        (show e.symm (L,a) ∉ A from fun hh => h fun i => hh i (mem_univ _)) _]
  simp_rw [coord]
  rw [← lintegral_prod _ m.aemeasurable,← P.map_eq]
  change (∫⁻ z, F (e.symm z) ∂(Measure.map _ _)) = _
  rw [lintegral_map m e.measurable]
  simp only [MeasurableEquiv.symm_apply_apply]
  change (∫⁻ x, A.indicator _ x ∂Measure.pi fun i => (μ i).prod (ν i)) = _
  rw [lintegral_indicator measA,Measure.restrict_pi_pi,← Measure.pi_map_pi (fun i => (mg i).aemeasurable),
    lintegral_map hf (show Measurable (fun (x : I → ℝ × ℝ) i => g i (x i)) from measurable_pi_lambda _ fun i => (mg i).comp (measurable_pi_apply i))]

end Product

def intervalRegion : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}

theorem measurable_intervalRegion : MeasurableSet intervalRegion :=
  (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)

noncomputable def lengthAge (μ : Measure ℝ) := (μ.prod volume).restrict intervalRegion

theorem age_marginal (μ : Measure ℝ) [SFinite μ] : (lengthAge μ).map Prod.snd = tailMeasure μ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_snd,tail_lintegral μ hf,lengthAge,← lintegral_indicator measurable_intervalRegion,
    lintegral_prod _ ((show Measurable (fun a : ℝ × ℝ => f a.2) from hf.comp measurable_snd).indicator measurable_intervalRegion).aemeasurable]
  apply lintegral_congr
  intro L
  have e (y : ℝ) : intervalRegion.indicator (fun p => f p.2) (L,y) = (Ioo 0 L).indicator f y := by
    simp [intervalRegion,indicator_apply]
  simp only [e,lintegral_indicator measurableSet_Ioo,restrict_Ioo_eq_restrict_Ico]

theorem residual_marginal (μ : Measure ℝ) [SFinite μ] :
    (lengthAge μ).map (fun p => p.1-p.2) = tailMeasure μ := by
  apply Measure.ext_of_lintegral
  intro f hf
  have m : Measurable (fun p : ℝ × ℝ => f (p.1-p.2)) := hf.comp (measurable_fst.sub measurable_snd)
  rw [lintegral_map hf (show Measurable (fun p : ℝ × ℝ => p.1-p.2) by fun_prop),tail_lintegral μ hf,lengthAge,
    ← lintegral_indicator measurable_intervalRegion,lintegral_prod _ (m.indicator measurable_intervalRegion).aemeasurable]
  apply lintegral_congr
  intro L
  have e (y : ℝ) : intervalRegion.indicator (fun p : ℝ × ℝ => f (p.1-p.2)) (L,y) =
      (Ioo 0 L).indicator f (L-y) := by
    by_cases hy : 0 < y ∧ y < L
    · rw [indicator_of_mem (show (L,y) ∈ intervalRegion from hy),indicator_of_mem
        (show L-y ∈ Ioo 0 L from ⟨by linarith [hy.2],by linarith [hy.1]⟩)]
    · rw [indicator_of_notMem (show (L,y) ∉ intervalRegion from hy),indicator_of_notMem
        (show L-y ∉ Ioo 0 L from fun h => hy ⟨by linarith [h.2],by linarith [h.1]⟩)]
  simp_rw [e]
  have pres := (volume : Measure ℝ).measurePreserving_sub_left L
  rw [← lintegral_map ((hf.indicator measurableSet_Ioo)) pres.measurable,pres.map_eq,
    lintegral_indicator measurableSet_Ioo,restrict_Ioo_eq_restrict_Ico]

end LeanQueueingTheory.Network.ServiceBox
