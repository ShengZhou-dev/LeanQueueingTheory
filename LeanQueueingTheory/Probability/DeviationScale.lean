import LeanQueueingTheory.Probability.EffectiveBandwidth
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Logarithmic probability scales, including impossible events -/
namespace LeanQueueingTheory.Probability.LargeDeviations
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section

/-- The normalized logarithm uses negative infinity for a zero probability
at every positive observation scale. -/
def logScale (p : ℝ≥0∞) (s : ℝ) : EReal := (s⁻¹ : ℝ) * p.log

theorem logScale_mono {p q : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s) (h : p ≤ q) :
    logScale p s ≤ logScale q s :=
  mul_le_mul_of_nonneg_left (ENNReal.logOrderIso.monotone h) (EReal.coe_nonneg.mpr (inv_nonneg.mpr hs))

theorem logScale_exp {s : ℝ} (hs : 0 < s) (c b : ℝ) :
    logScale (ENNReal.ofReal (exp (c+s*b))) s = ((c/s+b : ℝ) : EReal) := by
  rw [logScale, ENNReal.log_ofReal_of_pos (exp_pos _), Real.log_exp, ← EReal.coe_mul]
  congr 1
  field_simp

theorem exp_le_of_le_logScale {p : ℝ≥0∞} {s b : ℝ} (hs : 0 < s) (h : (b:EReal) ≤ logScale p s) :
    ENNReal.ofReal (exp (s*b)) ≤ p := by
  apply ENNReal.logOrderIso.le_iff_le.mp
  change (ENNReal.ofReal _).log ≤ p.log
  rw [ENNReal.log_ofReal_of_pos (exp_pos _),Real.log_exp,EReal.coe_mul]
  have e := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hs.le)
  simpa only [logScale,←mul_assoc,←EReal.coe_mul,mul_inv_cancel₀ hs.ne',EReal.coe_one,one_mul] using e

variable {ι : Type*} {l : Filter ι} [l.NeBot] {s : ι → ℝ} {p : ι → ℝ≥0∞} {b c : ℝ}

/-- A constant prefactor disappears even when some probabilities vanish. -/
theorem logScale_limsup (hs : Tendsto s l atTop)
    (hb : ∀ᶠ i in l, p i ≤ ENNReal.ofReal (exp (c+s i*b))) :
    limsup (fun i => logScale (p i) (s i)) l ≤ (b : EReal) := by
  have ht : Tendsto (fun i => ((c/s i+b : ℝ) : EReal)) l (𝓝 (b : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using ((tendsto_const_nhds (x := c)).div_atTop hs).add_const b
  apply le_trans (limsup_le_limsup ?_) ht.limsup_eq.le
  filter_upwards [hs.eventually_gt_atTop 0,hb] with i hi h
  exact (logScale_mono hi.le h).trans_eq (logScale_exp hi c b)

theorem logScale_liminf (hs : Tendsto s l atTop)
    (hb : ∀ᶠ i in l, ENNReal.ofReal (exp (c+s i*b)) ≤ p i) :
    (b : EReal) ≤ liminf (fun i => logScale (p i) (s i)) l := by
  have ht : Tendsto (fun i => ((c/s i+b : ℝ) : EReal)) l (𝓝 (b : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using ((tendsto_const_nhds (x := c)).div_atTop hs).add_const b
  rw [← ht.liminf_eq]
  apply liminf_le_liminf ?_
  filter_upwards [hs.eventually_gt_atTop 0,hb] with i hi h
  exact (logScale_exp hi c b).symm.le.trans (logScale_mono hi.le h)

end
end LeanQueueingTheory.Probability.LargeDeviations
