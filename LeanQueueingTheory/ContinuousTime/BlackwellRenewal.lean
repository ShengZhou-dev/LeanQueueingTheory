import LeanQueueingTheory.ContinuousTime.KeyRenewal
import Mathlib.Topology.UrysohnsLemma

/-! # Blackwell's renewal theorem, including endpoint conventions

Compact continuous upper and lower approximations give the same limit for
open, closed and half-open intervals. This also proves that the mass of a
single moving point tends to zero for nonarithmetic interarrivals.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Set Filter
open scoped MeasureTheory Topology ENNReal

/-- Positions of renewal epochs expressed as time elapsed at horizon `t`. -/
noncomputable def lagMeasure (U : Measure ℝ) (t : ℝ) := U.map (fun s => t-s)

instance (U : Measure ℝ) [IsLocallyFiniteMeasure U] (t : ℝ) :
    IsFiniteMeasureOnCompacts (lagMeasure U t) := by
  constructor
  intro K hK
  rw [lagMeasure, Measure.map_apply (by fun_prop) hK.measurableSet]
  exact ((Homeomorph.subLeft t).isClosedEmbedding.isCompact_preimage hK).measure_lt_top

private theorem cutoff (a b c d : ℝ) (hac : a < c) (hdb : d < b) :
    ∃ f : C(ℝ,ℝ), HasCompactSupport f ∧ ∀ M : Measure ℝ, [IsFiniteMeasureOnCompacts M] →
      M.real (Icc c d) ≤ (∫ x, f x ∂M) ∧ (∫ x, f x ∂M) ≤ M.real (Ioo a b) := by
  have sub : Icc c d ⊆ Ioo a b := fun _ h => ⟨hac.trans_le h.1, h.2.trans_lt hdb⟩
  obtain ⟨f,one,zero,hc,bound⟩ := exists_continuous_one_zero_of_isCompact isCompact_Icc
    isOpen_Ioo.isClosed_compl (disjoint_compl_right_iff_subset.mpr sub)
  refine ⟨f,hc,?_⟩
  intro M _
  have int := f.continuous.integrable_of_hasCompactSupport (μ := M) hc
  have il : Integrable ((Icc c d).indicator (1 : ℝ → ℝ)) M :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have iu : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) M :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const ((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne)
  rw [← integral_indicator_one measurableSet_Icc, ← integral_indicator_one measurableSet_Ioo]
  constructor
  · apply integral_mono il int
    intro x
    by_cases h : x ∈ Icc c d
    · rw [indicator_of_mem h, one h]
    · rw [indicator_of_notMem h]; exact (bound x).1
  · apply integral_mono int iu
    intro x
    by_cases h : x ∈ Ioo a b
    · rw [indicator_of_mem h]; exact (bound x).2
    · rw [indicator_of_notMem h, zero h]; rfl

theorem blackwell_lag (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ)
    (hn : Nonarithmetic μ) {a b : ℝ} (hab : a ≤ b) {A : Set ℝ}
    (lo : Ioo a b ⊆ A) (up : A ⊆ Icc a b) :
    Tendsto (fun t => (lagMeasure (visits μ) t).real A) atTop (𝓝 ((∫ x, x ∂μ)⁻¹*(b-a))) := by
  let U := visits μ
  let : IsLocallyFiniteMeasure U := visits_locally_finite μ hp
  let c := (∫ x, x ∂μ)⁻¹
  have cp : 0 < c := inv_pos.mpr hm
  have limit (f : C(ℝ,ℝ)) (hc : HasCompactSupport f) :
      Tendsto (fun t => ∫ x, f x ∂lagMeasure U t) atTop (𝓝 (c*∫ x, f x)) := by
    apply (key_renewal_compact μ hp hi hm hn f.continuous hc).congr
    intro t
    exact (integral_map (show AEMeasurable (fun s : ℝ => t-s) U by fun_prop)
      f.continuous.aestronglyMeasurable).symm
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let δ := (c*(b-a)-l)/(4*c)
    have dp : 0 < δ := div_pos (sub_pos.mpr hl) (by positivity)
    have eq : 4*c*δ = c*(b-a)-l := by dsimp only [δ]; field_simp
    obtain ⟨f,hc,cut⟩ := cutoff a b (a+δ) (b-δ) (by linarith) (by linarith)
    have H := (cut volume).1
    rw [Real.volume_real_Icc] at H
    have v := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans H) cp.le
    have large : l < c*∫ x, f x := by nlinarith
    filter_upwards [(limit f hc).eventually_const_lt large] with t ht
    exact ht.trans_le ((cut (lagMeasure U t)).2.trans
      (measureReal_mono lo ((measure_mono up).trans_lt isCompact_Icc.measure_lt_top).ne))
  · intro l hl
    let δ := (l-c*(b-a))/(4*c)
    have dp : 0 < δ := div_pos (sub_pos.mpr hl) (by positivity)
    have eq : 4*c*δ = l-c*(b-a) := by dsimp only [δ]; field_simp
    obtain ⟨f,hc,cut⟩ := cutoff (a-δ) (b+δ) a b (by linarith) (by linarith)
    have H := (cut volume).2
    rw [Real.volume_real_Ioo, max_eq_left (by linarith)] at H
    have v := mul_le_mul_of_nonneg_left H cp.le
    have small : c*∫ x, f x < l := by nlinarith
    filter_upwards [(limit f hc).eventually_lt_const small] with t ht
    exact ((measureReal_mono up isCompact_Icc.measure_lt_top.ne).trans (cut (lagMeasure U t)).1).trans_lt ht

end LeanQueueingTheory.ContinuousTime.Renewal
