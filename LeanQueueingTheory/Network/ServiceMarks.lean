import LeanQueueingTheory.Network.ServiceMixture

/-! # Fresh, equilibrium, and completed work at a service position -/
namespace LeanQueueingTheory.Network.ServiceBox
open MeasureTheory Set ProbabilityTheory
open LeanQueueingTheory.ContinuousTime.Renewal
open scoped ENNReal

/-- Service work is measured in units of the mean requirement of its class. -/
structure WorkLaw where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  nonneg : ∀ᵐ x ∂law, 0 ≤ x
  integrable : Integrable id law
  mean_one : (∫ x, x ∂law) = 1

attribute [instance] WorkLaw.probability

noncomputable def WorkLaw.residual (W : WorkLaw) := tailMeasure W.law

instance (W : WorkLaw) : IsProbabilityMeasure W.residual := by
  constructor
  have hn := W.nonneg
  rw [WorkLaw.residual,tailMeasure_mass _ hn,← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => x) W.integrable hn,W.mean_one]
  simp

/-- Converting a nonnegative service time of positive finite mean to work units. The
original service time is recovered by multiplying by its mean. -/
noncomputable def WorkLaw.normalize (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 ≤ x)
    (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ) : WorkLaw where
  law := μ.map (fun x => x/(∫ y, y ∂μ))
  probability := Measure.isProbabilityMeasure_map (by fun_prop)
  nonneg := (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (hp.mono fun _ h => div_nonneg h hm.le)
  integrable := (integrable_map_measure measurable_id.aestronglyMeasurable (by fun_prop)).mpr (hi.div_const _)
  mean_one := by rw [integral_map (by fun_prop) (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable,integral_div,div_self hm.ne']

variable {I : Type*} [Fintype I] [DecidableEq I]
private noncomputable def ageBase (j : Option I) (i : I) : Measure ℝ :=
  if j = some i then Measure.dirac 0 else volume

private instance (j : Option I) (i : I) : SigmaFinite (ageBase j i) := by
  unfold ageBase; split <;> infer_instance

private def markDomain (j : Option I) (i : I) : Set (ℝ × ℝ) :=
  if j = some i then univ else intervalRegion

omit [Fintype I] in
private theorem measurable_markDomain (j : Option I) (i : I) : MeasurableSet (markDomain j i) := by
  unfold markDomain
  split
  · exact MeasurableSet.univ
  · exact measurable_intervalRegion

private def project : Bool → ℝ × ℝ → ℝ
  | true, p => p.1-p.2
  | false, p => p.2

private theorem measurable_project (b : Bool) : Measurable (project b) := by
  cases b
  · exact measurable_snd
  · exact measurable_fst.sub measurable_snd

noncomputable def slotLaw (W : I → WorkLaw) (j : Option I) (fresh : Bool) (i : I) : Measure ℝ :=
  if j = some i then (if fresh then (W i).law else Measure.dirac 0) else (W i).residual

instance (W : I → WorkLaw) (j : Option I) (b : Bool) (i : I) : IsProbabilityMeasure (slotLaw W j b i) := by
  unfold slotLaw
  split <;> infer_instance

omit [Fintype I] in
private theorem mark_marginal (W : I → WorkLaw) (j : Option I) (b : Bool) (i : I) :
    ((((W i).law.prod (ageBase j i)).restrict (markDomain j i)).map (project b)) = slotLaw W j b i := by
  by_cases h : j = some i
  · simp only [ageBase,markDomain,slotLaw,h,if_true,Measure.restrict_univ,Measure.prod_dirac]
    rw [Measure.map_map (measurable_project b) measurable_prodMk_right]
    cases b
    · change (W i).law.map (fun _ => (0:ℝ)) = Measure.dirac 0
      simp
    · change (W i).law.map (fun x => x-0) = (W i).law
      simp
  · simp only [ageBase,markDomain,slotLaw,if_neg h]
    cases b
    · exact age_marginal (W i).law
    · exact residual_marginal (W i).law

noncomputable def productLaw (W : I → WorkLaw) (j : Option I) (b : Bool) := Measure.pi (slotLaw W j b)

instance (W : I → WorkLaw) (j : Option I) (b : Bool) : IsProbabilityMeasure (productLaw W j b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (slotLaw W j b)))

private theorem mixed_product (W : I → WorkLaw) (j : Option I) (b : Bool) {f : (I → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ L, (∫⁻ a in {a : I → ℝ | ∀ i, (L i,a i) ∈ markDomain j i},
      f (fun i => project b (L i,a i)) ∂Measure.pi (ageBase j)) ∂Measure.pi (fun i => (W i).law)) =
      ∫⁻ x, f x ∂productLaw W j b := by
  let : ∀ i, SigmaFinite (((((W i).law.prod (ageBase j i)).restrict (markDomain j i)).map (project b))) :=
    fun i => (mark_marginal W j b i) ▸ inferInstanceAs (SigmaFinite (slotLaw W j b i))
  have eq := mix_slots (fun i => (W i).law) (ageBase j) (markDomain j) (measurable_markDomain j)
    (fun _ => project b) (fun _ => measurable_project b) hf
  have md (L : I → ℝ) : MeasurableSet {a : I → ℝ | ∀ i, (L i,a i) ∈ markDomain j i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_const.prodMk (measurable_pi_apply i)) (measurable_markDomain j i)
  simp_rw [lintegral_indicator (md _),mark_marginal] at eq
  exact eq

variable {n : ℕ}

theorem mixed_box (W : Fin (n+1) → WorkLaw) {f : Ages n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ L, (∫⁻ a in box L, f a) ∂Measure.pi (fun i => (W i).law)) = ∫⁻ x, f x ∂productLaw W none false := by
  have e : ageBase (I := Fin (n+1)) none = fun _ => volume := funext fun _ => by simp [ageBase]
  simpa only [e,markDomain,reduceCtorEq,if_false,project,intervalRegion,mem_ofPred_eq,box,volume_pi] using mixed_product W none false hf

private theorem base_face (j : Fin (n+1)) :
    Measure.pi (ageBase (some j)) = (volume : Measure (Face n)).map (start j) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  have p := (measurePreserving_piFinSuccAbove (ageBase (some j)) j).symm
  have law : (ageBase (some j) j).prod (Measure.pi fun k => ageBase (some j) (j.succAbove k)) =
      (Measure.dirac (0:ℝ)).prod (volume : Measure (Face n)) := by
    simp only [ageBase,Option.some.injEq]
    have eq (k : Fin n) : (if j=j.succAbove k then Measure.dirac (0:ℝ) else volume) = volume := by
      rw [if_neg (Ne.symm (Fin.succAbove_ne j k))]
    simp only [eq]; rfl
  rw [← p.map_eq,law,Measure.dirac_prod,Measure.map_map e.symm.measurable measurable_prodMk_left]
  rfl

def faceWork (b : Bool) (L : Ages n) (j : Fin (n+1)) (y : Face n) : Ages n :=
  fun i => project b (L i,start j y i)

theorem mixed_face (W : Fin (n+1) → WorkLaw) (j : Fin (n+1)) (b : Bool)
    {f : Ages n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ L, (∫⁻ y in faceBox L j, f (faceWork b L j y)) ∂Measure.pi (fun i => (W i).law)) =
      ∫⁻ x, f x ∂productLaw W (some j) b := by
  rw [← mixed_product W (some j) b hf,base_face]
  apply lintegral_congr
  intro L
  let T := {a : Ages n | ∀ i, (L i,a i) ∈ markDomain (some j) i}
  have cut : start j ⁻¹' T = faceBox L j := by
    ext y
    change (∀ i, (L i,start j y i) ∈ markDomain (some j) i) ↔ _
    rw [j.forall_iff_succAbove]
    simp [markDomain,start,faceBox,intervalRegion]
  have mt : MeasurableSet T := by
    dsimp only [T]
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_const.prodMk (measurable_pi_apply i)) (measurable_markDomain _ _)
  rw [show {a : Ages n | ∀ i, (L i,a i) ∈ markDomain (some j) i} = T from rfl,
    Measure.restrict_map (measurable_start j) mt,cut,lintegral_map (f := fun a : Ages n => f (fun i => project b (L i,a i))) (hf.comp
      (show Measurable (fun a : Ages n => fun i => project b (L i,a i)) from
        measurable_pi_lambda _ fun i => (measurable_project b).comp (measurable_const.prodMk (measurable_pi_apply i))))
      (measurable_start j)]
  rfl

end LeanQueueingTheory.Network.ServiceBox
