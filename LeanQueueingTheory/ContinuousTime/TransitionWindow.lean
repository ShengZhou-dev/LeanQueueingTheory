import LeanQueueingTheory.ContinuousTime.LevelCrossing
import Mathlib.MeasureTheory.Integral.Prod

/-! # Stationary flow of a random finite list of transitions

Each transition in the window receives unit mass. Equality of the endpoint
laws yields equal incoming and outgoing measures even for unbounded jumps. -/
namespace LeanQueueingTheory.ContinuousTime.TransitionWindow
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (x : Ω → ℕ → ℕ) (k : Ω → ℕ)

noncomputable def events := ((P.prod Measure.count).restrict {w : Ω × ℕ | w.2 < k w.1}).map
  (fun w => (x w.1 w.2,x w.1 (w.2+1)))

theorem integrate (hx : ∀ i, Measurable (fun w => x w i)) (hk : Measurable k) (f : ℕ × ℕ → ℝ≥0∞) :
    ∫⁻ z, f z ∂events P x k = ∫⁻ w, ∑ i ∈ Finset.range (k w), f (x w i,x w (i+1)) ∂P := by
  let D := {w : Ω × ℕ | w.2 < k w.1}
  let mark := fun w : Ω × ℕ => (x w.1 w.2,x w.1 (w.2+1))
  have hd : MeasurableSet D := measurableSet_lt measurable_snd (hk.comp measurable_fst)
  have hm : Measurable mark := measurable_from_prod_countable_left (fun i => (hx i).prodMk (hx (i+1)))
  rw [events,lintegral_map Measurable.of_discrete hm,←lintegral_indicator hd,lintegral_prod]
  · apply lintegral_congr
    intro w
    have e : (fun i : ℕ => D.indicator (fun v => f (mark v)) (w,i)) =
        (Finset.range (k w) : Set ℕ).indicator (fun i => f (x w i,x w (i+1))) := by
      ext i; simp [D,mark,Set.indicator]
    rw [e,lintegral_indicator (Finset.range _).measurableSet,lintegral_finset]
    simp
  · exact ((Measurable.of_discrete.comp hm).indicator hd).aemeasurable

private theorem telescope (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.range n, y i)+y n = (∑ i ∈ Finset.range n, y (i+1))+y 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    calc
      _ = (∑ i ∈ Finset.range n, y (i+1))+y 0+y (n+1) := by rw [ih]
      _ = _ := by ac_rfl

theorem balance [IsProbabilityMeasure P] (hx : ∀ i, Measurable (fun w => x w i)) (hk : Measurable k)
    {μ : Measure ℕ} (hs : HasLaw (fun w => x w 0) μ P) (he : HasLaw (fun w => x w (k w)) μ P) :
    (events P x k).fst = (events P x k).snd := by
  ext D hD
  let f := D.indicator (fun _ => (1:ℝ≥0∞))
  have hh : (∫⁻ z, f z.1 ∂events P x k) = ∫⁻ z, f z.2 ∂events P x k := by
    rw [integrate P x k hx hk,integrate P x k hx hk]
    have iden := lintegral_congr (μ := P) (fun w => telescope (fun i => f (x w i)) (k w))
    have mend : Measurable (fun w => x w (k w)) :=
      (measurable_from_prod_countable_left (f := fun z : Ω × ℕ => x z.1 z.2) hx).comp (measurable_id.prodMk hk)
    rw [lintegral_add_right _ (show Measurable (fun w => f (x w (k w))) from (Measurable.of_discrete (f := f)).comp mend),
      lintegral_add_right _ (show Measurable (fun w => f (x w 0)) from (Measurable.of_discrete (f := f)).comp (hx 0))] at iden
    have ep {y : Ω → ℕ} (h : HasLaw y μ P) : (∫⁻ w, f (y w) ∂P) = μ D := by
      rw [←h.map_eq,←lintegral_map' (f := f) Measurable.of_discrete.aemeasurable h.aemeasurable]
      exact (lintegral_indicator hD _).trans (setLIntegral_one _)
    rw [ep he,ep hs] at iden
    let := hs.isProbabilityMeasure_iff.mp inferInstance
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp iden
  have obs (g : ℕ × ℕ → ℕ) : (∫⁻ z, f (g z) ∂events P x k) = events P x k (g ⁻¹' D) := by
    change (∫⁻ z, (D.indicator (fun _ => (1:ℝ≥0∞))) (g z) ∂_) = _
    simp_rw [←indicator_comp_right]
    rw [lintegral_indicator (Measurable.of_discrete hD)]
    simp
  rwa [obs,obs,←Measure.fst_apply hD,←Measure.snd_apply hD] at hh

end LeanQueueingTheory.ContinuousTime.TransitionWindow
