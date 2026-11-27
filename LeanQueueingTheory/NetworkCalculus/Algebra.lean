import LeanQueueingTheory.NetworkCalculus.MinPlus
import Mathlib.Data.EReal.Operations

/-! # Min-plus identities and the time-shift impulse -/
namespace LeanQueueingTheory.NetworkCalculus
open scoped NNReal ENNReal

theorem antitone_conv {f g : Curve} (hf : Antitone f) : Antitone (conv f g) := by
  intro s t h
  apply le_conv
  rintro u v rfl
  have hh : u+(t-(u+v))+v=t := by
    rw [add_right_comm, add_tsub_cancel_of_le h]
  rw [←hh]
  exact (conv_le ..).trans (add_le_add (hf le_self_add) le_rfl)

theorem conv_min (f g h : Curve) :
    conv (fun t => min (f t) (g t)) h = fun t => min (conv f h t) (conv g h t) := by
  ext t
  apply le_antisymm
  · exact le_min (conv_mono (fun _ => min_le_left ..) le_rfl t)
      (conv_mono (fun _ => min_le_right ..) le_rfl t)
  · apply le_conv
    rintro u v rfl
    rcases le_total (f u) (g u) with hfg | hgf
    · rw [min_eq_left hfg]
      exact (min_le_left ..).trans (conv_le f h u v)
    · rw [min_eq_right hgf]
      exact (min_le_right ..).trans (conv_le g h u v)

theorem conv_top (f : Curve) : conv f (fun _ => ⊤) = fun _ => ⊤ := by
  ext t
  exact top_unique (le_conv (by simp))

theorem min_top (f : Curve) (t : ℝ≥0) : min (f t) ⊤ = f t := min_eq_left le_top

theorem conv_const_add (f g : Curve) (c : ℝ≥0∞) :
    conv (fun t => c+f t) g = fun t => c + conv f g t := by
  ext t
  simp only [conv,ENNReal.add_iInf,add_assoc]

noncomputable def impulse (T : ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ := if t ≤ T then 0 else ⊤

theorem conv_impulse {f : Curve} (hf : Monotone f) (T t : ℝ≥0) :
    conv f (impulse T) t = f (t-T) := by
  apply le_antisymm
  · have hv : (t-T) + min t T = t := by
      rcases le_total t T with h | h
      · rw [tsub_eq_zero_of_le h, min_eq_left h, zero_add]
      · rw [min_eq_right h, tsub_add_cancel_of_le h]
    have he := conv_le f (impulse T) (t-T) (min t T)
    simpa [impulse,min_le_right,hv] using he
  · apply le_conv
    rintro u v rfl
    by_cases hv : v ≤ T
    · rw [impulse,if_pos hv,add_zero]
      exact hf (tsub_le_iff_right.mpr (add_le_add le_rfl hv))
    · simp [impulse,hv]

theorem conv_unit (f : Curve) (t : ℝ≥0) : conv f (impulse 0) t = f t := by
  apply le_antisymm
  · simpa [impulse] using conv_le f (impulse 0) t 0
  · apply le_conv
    rintro u v rfl
    by_cases hv : v = 0 <;> simp [impulse,hv]

/-- The signed deconvolution is also defined when all differences are negative. -/
noncomputable def signedDeconv (f g : Curve) (t : ℝ≥0) : EReal :=
  ⨆ u, (f (t+u) : EReal) - (g u : EReal)

private theorem toENNReal_le_iff {x : EReal} {y : ℝ≥0∞} : x.toENNReal ≤ y ↔ x ≤ (y : EReal) := by
  rw [←EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal_eq_max, max_le_iff]
  simp [EReal.coe_ennreal_nonneg]

theorem signed_deconv_positivePart (f g : Curve) (t : ℝ≥0) :
    (signedDeconv f g t).toENNReal = deconv f g t := by
  have eq (u : ℝ≥0) : ((f (t+u) : EReal) - (g u : EReal)).toENNReal = f (t+u) - g u := by
    simp [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _)]
  apply le_antisymm
  · apply toENNReal_le_iff.mpr
    apply iSup_le
    intro u
    exact toENNReal_le_iff.mp ((eq u).trans_le (le_deconv f g t u))
  · apply iSup_le
    intro u
    rw [←eq u, toENNReal_le_iff]
    exact (le_iSup (fun u => (f (t+u) : EReal) - (g u : EReal)) u).trans
      (toENNReal_le_iff.mp le_rfl)

theorem signed_deconv_of_zero (f g : Curve) (hz : g 0 = 0) (t : ℝ≥0) :
    (deconv f g t : EReal) = signedDeconv f g t := by
  rw [←signed_deconv_positivePart]
  apply EReal.coe_toENNReal
  have hh := le_iSup (fun u => (f (t+u) : EReal) - (g u : EReal)) 0
  exact (EReal.coe_ennreal_nonneg (f t)).trans (by simpa [hz,signedDeconv] using hh)

end LeanQueueingTheory.NetworkCalculus
