import LeanQueueingTheory.Markov.MarkedHistory

/-! # Past outputs and unused input marks at a clock-selected observation time -/
namespace LeanQueueingTheory.Markov.MarkedOutput
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability.IidSequence
variable {E M F C H : Type*} [MeasurableSpace E] [MeasurableSpace M] [MeasurableSpace F]
  [MeasurableSpace C] [MeasurableSpace H]
variable (record : E × M → F) (step : E × M → E)

/-- The part of an observation available without seeing the state consists of
all past output marks and the remaining independent input stream. -/
def splitAt (k : ℕ) (z : E × (ℕ → M)) :=
  let y := (restart step)^[k] z
  (y.1,((fun i : Fin k => marks record step z i.val),y.2))

variable (hf : Measurable record) (hs : Measurable step)
    (π : Measure E) [IsProbabilityMeasure π] (μ : Measure M) [IsProbabilityMeasure μ]
    (ρ : Measure F) [IsProbabilityMeasure ρ]
    (one : HasLaw (fun z => (record z,step z)) (ρ.prod π) (π.prod μ))
include hf hs one

theorem split_law (n : ℕ) :
    let Q := Measure.infinitePi (fun _ : ℕ => μ)
    MeasurePreserving (splitAt record step n) (π.prod Q) (π.prod ((Measure.pi (fun _ : Fin n => ρ)).prod Q)) := by
  intro Q
  let ν := Measure.pi (fun _ : Fin n => ρ)
  have h := cut record step hf hs π μ ρ one n
  exact (measurePreserving_prodAssoc π ν Q).comp (((Measure.measurePreserving_swap (μ := ν) (ν := π)).prod
    (MeasurePreserving.id Q)).comp (((measurePreserving_prodAssoc ν π Q).symm).comp h))

/-- `k` can depend on the whole independent proposal clock. Consequently the observer
may use every clock time, every past output and every fresh innovation jointly. -/
theorem independent_clock_history (P : Measure C) [IsProbabilityMeasure P] (k : C → ℕ) (hk : Measurable k)
    (view : (n : ℕ) → C × ((Fin n → F) × (ℕ → M)) → H) (hv : ∀ n,Measurable (view n)) :
    let Q := Measure.infinitePi (fun _ : ℕ => μ)
    IndepFun (fun z : C × (E × (ℕ → M)) => (splitAt record step (k z.1) z.2).1)
      (fun z => view (k z.1) (z.1,(splitAt record step (k z.1) z.2).2)) (P.prod (π.prod Q)) := by
  intro Q
  let W := π.prod Q
  let S := splitAt record step
  let ν (n : ℕ) := (Measure.pi (fun _ : Fin n => ρ)).prod Q
  have law (n : ℕ) : MeasurePreserving (S n) W (π.prod (ν n)) := split_law record step hf hs π μ ρ one n
  let X := fun z : C × (E × (ℕ → M)) => (S (k z.1) z.2).1
  let Y := fun z : C × (E × (ℕ → M)) => view (k z.1) (z.1,(S (k z.1) z.2).2)
  have mx : Measurable X := (measurable_from_prod_countable_right (f := fun v : ℕ × (E × (ℕ → M)) => (S v.1 v.2).1) (fun n => (law n).measurable.fst)).comp
    ((hk.comp measurable_fst).prodMk measurable_snd)
  have my : Measurable Y := (measurable_from_prod_countable_right (f := fun v : ℕ × (C × (E × (ℕ → M))) => view v.1 (v.2.1,(S v.1 v.2.2).2)) (fun n => (hv n).comp (measurable_fst.prodMk
    ((law n).measurable.snd.comp measurable_snd)))).comp ((hk.comp measurable_fst).prodMk measurable_id)
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr; intro A B ha hb
  change (P.prod W) (X ⁻¹' A ∩ Y ⁻¹' B)=(P.prod W) (X ⁻¹' A)*(P.prod W) (Y ⁻¹' B)
  have marginal (c : C) : W (Prod.mk c ⁻¹' (X ⁻¹' A))=π A := by
    exact ((measurePreserving_fst.comp (law (k c))).hasLaw.measure_eq ha)
  have joint (c : C) : W (Prod.mk c ⁻¹' (X ⁻¹' A ∩ Y ⁻¹' B))=π A*W (Prod.mk c ⁻¹' (Y ⁻¹' B)) := by
    let B' := (fun d => view (k c) (c,d)) ⁻¹' B
    have mb : MeasurableSet B' := ((hv _).comp measurable_prodMk_left) hb
    have e := (law (k c)).hasLaw.measure_eq (p := fun z => z∈A ×ˢ B') (ha.prod mb)
    have e' := (measurePreserving_snd.comp (law (k c))).hasLaw.measure_eq mb
    exact e.trans ((Measure.prod_prod A B').trans (congrArg (π A*·) e'.symm))
  rw [Measure.prod_apply ((mx ha).inter (my hb)),Measure.prod_apply (mx ha),Measure.prod_apply (my hb)]
  simp_rw [marginal,joint]; rw [lintegral_const,measure_univ,mul_one,lintegral_const_mul _ (measurable_measure_prodMk_left (my hb))]

end LeanQueueingTheory.Markov.MarkedOutput
