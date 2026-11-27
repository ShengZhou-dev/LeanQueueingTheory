import LeanQueueingTheory.Markov.ServiceFlightProcess
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Time stationarity from the invariant law at service events -/
namespace LeanQueueingTheory.Markov.ServiceFlight
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]

private theorem translate_interval (g : ℝ → ℝ≥0∞) (a b : ℝ) :
    (∫⁻ u in Ico 0 b, g (a+u)) = ∫⁻ u in Ico a (a+b), g u := by
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
    ← lintegral_add_left_eq_self (μ := volume) ((Ico a (a+b)).indicator g) a]
  apply lintegral_congr
  intro u
  simp [indicator_apply]

private theorem telescope (g : ℝ → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ u in Ico 0 b, g (a+u)) + (∫⁻ u in Ico 0 a, g u) =
      (∫⁻ u in Ico 0 b, g u) + (∫⁻ u in Ico 0 a, g (b+u)) := by
  rw [translate_interval,translate_interval,add_comm,← lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,
    Ico_union_Ico_eq_Ico ha (le_add_of_nonneg_right hb), ← lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,
    Ico_union_Ico_eq_Ico hb (le_add_of_nonneg_right ha),add_comm a b]

variable (M : Model E X)

private theorem variable_integral {F : E × ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z => ∫⁻ u in Ico 0 (M.duration z), F (z,u)) := by
  simp_rw [← lintegral_indicator measurableSet_Ico]
  apply Measurable.lintegral_prod_right' (f := fun p : E × ℝ =>
    (Ico 0 (M.duration p.1)).indicator (fun t => F (p.1,t)) p.2)
  have m : MeasurableSet {p : E × ℝ | 0 ≤ p.2 ∧ p.2 < M.duration p.1} :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd
      (M.measurable_duration.comp measurable_fst))
  exact hF.indicator m

/-- Under finite stationary event intensity, choosing a time uniformly in
each flight with weight proportional to its duration is invariant at every
later time. The future is constructed from the event kernel. -/
theorem stationary (η : Measure E) [IsFiniteMeasure η] (inv : M.jump.Invariant η)
    {f : X → ℝ≥0∞} (hf : Measurable f) (bound : ∀ x, f x ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ z, (∫⁻ u in Ico 0 (M.duration z), future M f (z,t+u)) ∂η) =
      ∫⁻ z, (∫⁻ u in Ico 0 (M.duration z), f (M.observe (z,u))) ∂η := by
  let H := future M f
  have mH : Measurable H := measurable_future M hf
  let V := volume.restrict (Ico 0 t)
  have B (z) (u : ℝ) (hu : 0 ≤ u) : H (z,M.duration z+u) = ∫⁻ y, H (y,u) ∂M.jump z := by
    rw [show H (z,M.duration z+u) = _ from future_equation M hf z _]
    simp [not_lt.mpr hu,H]
  have equal :
      (∫⁻ z, (∫⁻ u, H (z,M.duration z+u) ∂V) ∂η) = ∫⁻ z, (∫⁻ u, H (z,u) ∂V) ∂η := by
    have mt : Measurable (fun p : E × ℝ => H (p.1,M.duration p.1+p.2)) :=
      mH.comp (measurable_fst.prodMk ((M.measurable_duration.comp measurable_fst).add measurable_snd))
    rw [lintegral_lintegral_swap (f := fun z u => H (z,M.duration z+u)) (μ := η) (ν := V) mt.aemeasurable,
      lintegral_lintegral_swap (f := fun z u => H (z,u)) (μ := η) (ν := V) mH.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (0:ℝ)) (b := t))] with u hu
    simp_rw [B _ u hu.1]
    rw [← Measure.lintegral_bind M.jump.aemeasurable
      (show AEMeasurable (fun y => H (y,u)) _ from (mH.comp (measurable_id.prodMk measurable_const)).aemeasurable),inv.def]
  let correction := ∫⁻ z, (∫⁻ u, H (z,u) ∂V) ∂η
  have fin : correction ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono fun z => lintegral_mono fun u => future_bound M bound (z,u))
    simpa [V] using ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := t)) (measure_ne_top η univ)
  have correct (z) : (∫⁻ u in Ico 0 (M.duration z), H (z,u)) =
      ∫⁻ u in Ico 0 (M.duration z), f (M.observe (z,u)) := by
    apply setLIntegral_congr_fun measurableSet_Ico
    intro u hu
    exact (future_equation M hf z u).trans (if_pos hu.2)
  have shifted := variable_integral M (F := fun p => H (p.1,t+p.2))
    (mH.comp (measurable_fst.prodMk (measurable_const.add measurable_snd)))
  apply (ENNReal.add_left_inj fin).mp
  change (∫⁻ z, (∫⁻ u in Ico 0 (M.duration z), H (z,t+u)) ∂η) + correction = _
  unfold correction
  conv_rhs => rw [← equal]
  simp_rw [← correct]
  rw [← lintegral_add_left shifted, ← lintegral_add_left (variable_integral M mH)]
  apply lintegral_congr
  intro z
  exact telescope (fun u => H (z,u)) ht (M.nonneg z)

end LeanQueueingTheory.Markov.ServiceFlight
