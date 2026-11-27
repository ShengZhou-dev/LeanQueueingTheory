import LeanQueueingTheory.Queue.BusyServiceMoments

/-! # Time to clear initial work while higher-priority arrivals overtake

An arbitrary amount of work must be served before the tagged customer.
Incoming higher-priority jobs during that work then start an ordinary
busy period. Integration over the duration-dependent Poisson count yields
the multiplicative factor for the mean delay.
-/
namespace LeanQueueingTheory.Queue.BusyService
open MeasureTheory ProbabilityTheory Probability.Randomization
open scoped NNReal ENNReal

variable (B : Measure ℝ≥0) [IsProbabilityMeasure B] (r : ℝ≥0)
  (hm : Integrable (fun x : ℝ≥0 => (x:ℝ)) B) (stable : (r:ℝ)*(∫ x : ℝ≥0,(x:ℝ) ∂B)<1)
include hm stable

theorem many_mean (i : ℕ) :
    Integrable (fun w => (duration i w:ℝ)) (inputs (marks B r)) ∧
    (∫ w,(duration i w:ℝ) ∂inputs (marks B r))=(i:ℝ)*(∫ x : ℝ≥0,(x:ℝ) ∂busyLaw B r 1) := by
  let D:=busyLaw B r 1
  let P:=Measure.pi (fun _ : Fin i => D)
  let sum (w : Fin i → ℝ≥0) := ∑ j,(w j:ℝ)
  have coord (j : Fin i) := (measurePreserving_eval (fun _ : Fin i => D) j)
  have hi:= (busy_mean B r hm stable).1
  have hcoord (j : Fin i) : Integrable (fun w : Fin i → ℝ≥0 => (w j:ℝ)) P := (coord j).integrable_comp_of_integrable hi
  have isum : Integrable sum P := integrable_finsetSum _ (fun j _ => hcoord j)
  have ms : Measurable sum := Finset.measurable_fun_sum _ (fun j _ => NNReal.continuous_coe.measurable.comp (measurable_pi_apply j))
  let Q:=inputs (marks B r)
  let f (w : Path) := (duration i w:ℝ)
  have mf : Measurable f := NNReal.continuous_coe.measurable.comp (measurable_duration i)
  have eq : Q.map f=P.map sum := by
    have e:=convolution B r hm stable i
    change ((Q.map (duration i)).map NNReal.toReal)=P.map sum at e
    rw [Measure.map_map NNReal.continuous_coe.measurable (measurable_duration i)] at e; exact e
  have ident : IdentDistrib f sum Q P := ⟨mf.aemeasurable,ms.aemeasurable,eq⟩
  refine ⟨ident.integrable_iff.mpr isum,ident.integral_eq.trans ?_⟩
  change (∫ w,∑ j,(w j:ℝ) ∂P)=_
  rw [integral_finsetSum _ (fun j _ => hcoord j)]
  have vals (j : Fin i) : (∫ w : Fin i → ℝ≥0,(w j:ℝ) ∂P)=∫ x : ℝ≥0,(x:ℝ) ∂D :=
    (coord j).hasLaw.integral_comp NNReal.continuous_coe.measurable.aestronglyMeasurable
  simp [vals,D]

/-- Mark the initial work by the number of higher-priority arrivals while
it is served; the remaining input stream is independent of that mark. -/
noncomputable def clear (z : Mark × Path) : ℝ≥0 := z.1.1+duration z.1.2 z.2

omit [IsProbabilityMeasure B] hm stable in
theorem measurable_clear : Measurable clear := by
  have md : Measurable (fun z : ℕ × Path => duration z.1 z.2) := measurable_from_prod_countable_right measurable_duration
  exact (measurable_fst.comp measurable_fst).add (md.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem clear_mean (H : Measure ℝ≥0) [IsProbabilityMeasure H] (hH : Integrable (fun t : ℝ≥0 => (t:ℝ)) H) :
    let L:=(marks H r).prod (inputs (marks B r))
    Integrable (fun z => (clear z:ℝ)) L ∧
    (∫ z,(clear z:ℝ) ∂L)=(∫ t : ℝ≥0,(t:ℝ) ∂H)/(1-(r:ℝ)*(∫ t : ℝ≥0,(t:ℝ) ∂B)) := by
  intro L
  let Q:=inputs (marks B r); let J:=marks H r
  let m:=∫ x : ℝ≥0,(x:ℝ) ∂busyLaw B r 1
  have lb : HasLaw Prod.fst H J := ⟨measurable_fst.aemeasurable,Measure.fst_compProd ..⟩
  have la : HasLaw Prod.snd (arrivals r ∘ₘ H) J := ⟨measurable_snd.aemeasurable,Measure.snd_compProd ..⟩
  have ib : Integrable (fun a : Mark => (a.1:ℝ)) J := (lb.measurePreserving measurable_fst).integrable_comp_of_integrable hH
  have ia : Integrable (fun a : Mark => (a.2:ℝ)) J := (la.measurePreserving measurable_snd).integrable_comp_of_integrable (integrable_service_count H r hH)
  have eq (a : Mark) : (∫ w,(clear (a,w):ℝ) ∂Q)=a.1+(a.2:ℝ)*m := by
    change (∫ w,(a.1:ℝ)+(duration a.2 w:ℝ) ∂inputs (marks B r))=_
    rw [integral_add (integrable_const _) (many_mean B r hm stable a.2).1,(many_mean B r hm stable a.2).2,integral_const,probReal_univ,one_smul]
  have ic : Integrable (fun z => (clear z:ℝ)) L := by
    apply (integrable_prod_iff (NNReal.continuous_coe.measurable.comp measurable_clear).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun a => (integrable_const (μ := Q) (a.1:ℝ)).add (many_mean B r hm stable a.2).1),?_⟩
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (clear _).coe_nonneg]
    change Integrable (fun a : Mark => ∫ w,(clear (a,w):ℝ) ∂Q) J
    simp_rw [eq]; exact ib.add (ia.mul_const m)
  refine ⟨ic,?_⟩
  rw [integral_prod _ ic]
  change (∫ a : Mark,∫ w,(clear (a,w):ℝ) ∂Q ∂J)=_
  simp_rw [eq]
  rw [integral_add ib (ia.mul_const m),integral_mul_const]
  have bval : (∫ a : Mark,(a.1:ℝ) ∂J)=∫ b : ℝ≥0,(b:ℝ) ∂H := lb.integral_comp NNReal.continuous_coe.measurable.aestronglyMeasurable
  have aval : (∫ a : Mark,(a.2:ℝ) ∂J)=(r:ℝ)*∫ b : ℝ≥0,(b:ℝ) ∂H :=
    (la.integral_comp (f := fun n : ℕ => (n:ℝ)) Measurable.of_discrete.aestronglyMeasurable).trans (service_count_mean H r hH)
  rw [bval,aval,show m=_ from (busy_mean B r hm stable).2]
  field_simp [(sub_pos.mpr stable).ne']; ring

end LeanQueueingTheory.Queue.BusyService
