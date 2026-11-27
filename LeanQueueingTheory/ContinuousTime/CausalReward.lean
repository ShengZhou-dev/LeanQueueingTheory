import LeanQueueingTheory.ContinuousTime.RenewalConvolution
import LeanQueueingTheory.ContinuousTime.RenewalTailMeasure

/-! # Continuous causal rewards under convolution on the positive half-line -/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Set Filter
open scoped MeasureTheory Topology ENNReal

structure Causal (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  before : ∀ t < 0, f t = 0

structure HalfLine (M : Measure ℝ) : Prop where
  nonneg : ∀ᵐ x ∂M, 0 ≤ x
  finite : ∀ t, M (Iic t) < ∞

variable {A B : Measure ℝ} {f g : ℝ → ℝ}

theorem HalfLine.conv (hA : HalfLine A) (hB : HalfLine B) : HalfLine (A ∗ B) := by
  let := locally_finite_Iic hB.finite
  exact ⟨conv_nonneg A B hA.nonneg hB.nonneg, fun t => (conv_Iic_bound A B hA.nonneg hB.nonneg t).trans_lt
    (ENNReal.mul_lt_top (hA.finite t) (hB.finite t))⟩

theorem visits_halfLine (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x) : HalfLine (visits μ) :=
  ⟨visits_nonneg μ (hp.mono fun _ h => h.le), visits_Iic_lt_top μ hp⟩

theorem calendar_halfLine : HalfLine calendar :=
  ⟨ae_restrict_mem measurableSet_Ici, fun t => (calendar_Iic t).trans_lt ENNReal.ofReal_lt_top⟩

theorem Causal.sub (hf : Causal f) (hg : Causal g) : Causal (fun t => f t-g t) :=
  ⟨hf.continuous.sub hg.continuous, fun t ht => by rw [hf.before t ht, hg.before t ht, sub_self]⟩

theorem Causal.add (hf : Causal f) (hg : Causal g) : Causal (fun t => f t+g t) :=
  ⟨hf.continuous.add hg.continuous, fun t ht => by rw [hf.before t ht, hg.before t ht, add_zero]⟩

theorem Causal.const_mul (hf : Causal f) (c : ℝ) : Causal (fun t => c*f t) :=
  ⟨continuous_const.mul hf.continuous, fun t ht => by rw [hf.before t ht, mul_zero]⟩

theorem Causal.shift (hf : Causal f) {a : ℝ} (ha : 0 ≤ a) : Causal (fun t => f (t-a)) :=
  ⟨hf.continuous.comp (continuous_id.sub continuous_const), fun _ ht => hf.before _ ((sub_le_self _ ha).trans_lt ht)⟩

private theorem reward_domination (hA : HalfLine A) (hf : Causal f) (u : ℝ) :
    ∃ b : ℝ → ℝ, Integrable b A ∧ ∀ t ≤ u, ∀ᵐ s ∂A, ‖f (t-s)‖ ≤ b s := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (max u 0)) hf.continuous.continuousOn
  have cp : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,le_max_right ..⟩)
  refine ⟨(Iic u).indicator (fun _ => C), (integrableOn_const (hA.finite u).ne).integrable_indicator measurableSet_Iic, ?_⟩
  intro t ht
  filter_upwards [hA.nonneg] with s hs
  by_cases hu : s ≤ u
  · rw [indicator_of_mem (show s ∈ Iic u from hu)]
    by_cases h : 0 ≤ t-s
    · exact hC _ ⟨h,(sub_le_self _ hs).trans (ht.trans (le_max_left ..))⟩
    · simp [hf.before _ (lt_of_not_ge h),cp]
  · rw [indicator_of_notMem (show s ∉ Iic u from hu), hf.before _ (by linarith), norm_zero]

theorem HalfLine.integrable (hA : HalfLine A) (hf : Causal f) (t : ℝ) :
    Integrable (fun s => f (t-s)) A := by
  obtain ⟨_,I,b⟩ := reward_domination hA hf t
  exact I.mono' (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (b t le_rfl)

theorem HalfLine.causal_reward (hA : HalfLine A) (hf : Causal f) : Causal (reward A f) := by
  refine ⟨continuous_iff_continuousAt.mpr fun t => ?_, fun _ ht => reward_before hA.nonneg hf.before ht⟩
  obtain ⟨b,I,B⟩ := reward_domination hA hf (t+1)
  exact continuousAt_of_dominated (bound := b) (.of_forall fun _ =>
    (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.mono (Iic_mem_nhds (show t < t+1 by linarith)) fun x hx => B x hx) I
    (.of_forall fun _ => (hf.continuous.comp (continuous_id.sub continuous_const)).continuousAt)

theorem HalfLine.reward_conv (hA : HalfLine A) (hB : HalfLine B) (hf : Causal f) (t : ℝ) :
    reward (A ∗ B) f t = reward A (reward B f) t := by
  let := locally_finite_Iic hA.finite
  let := locally_finite_Iic hB.finite
  exact Renewal.reward_conv A B t ((hA.conv hB).integrable hf t)

theorem HalfLine.exchange (hA : HalfLine A) (hB : HalfLine B) (hf : Causal f) :
    reward A (reward B f) = reward B (reward A f) := by
  let := locally_finite_Iic hA.finite
  let := locally_finite_Iic hB.finite
  ext t
  rw [← hA.reward_conv hB hf, Measure.conv_comm, hB.reward_conv hA hf]

theorem HalfLine.reward_sub (hA : HalfLine A) (hf : Causal f) (hg : Causal g) (t : ℝ) :
    reward A (fun y => f y-g y) t = reward A f t - reward A g t :=
  integral_sub (hA.integrable hf t) (hA.integrable hg t)

theorem HalfLine.reward_add (hA : HalfLine A) (hf : Causal f) (hg : Causal g) (t : ℝ) :
    reward A (fun y => f y+g y) t = reward A f t + reward A g t :=
  integral_add (hA.integrable hf t) (hA.integrable hg t)

theorem reward_const_mul (c : ℝ) (M : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    reward M (fun y => c*f y) t = c*reward M f t := integral_const_mul ..

theorem reward_shift (M : Measure ℝ) (f : ℝ → ℝ) (t a : ℝ) :
    reward M (fun y => f (y-a)) t = reward M f (t-a) := by
  simp only [reward, sub_right_comm t _ a]

end LeanQueueingTheory.ContinuousTime.Renewal
