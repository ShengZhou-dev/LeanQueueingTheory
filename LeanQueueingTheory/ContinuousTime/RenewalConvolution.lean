import LeanQueueingTheory.ContinuousTime.RenewalScaledReward

/-! # Convolution calculus for locally finite renewal measures on the half-line -/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory Topology

theorem conv_nonneg (A B : Measure ℝ) [SFinite B]
    (hA : ∀ᵐ x ∂A, 0 ≤ x) (hB : ∀ᵐ x ∂B, 0 ≤ x) : ∀ᵐ x ∂(A ∗ B), 0 ≤ x := by
  rw [Measure.conv]
  apply (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA, Measure.quasiMeasurePreserving_snd.ae hB]
    with z hz hw
  exact add_nonneg hz hw

theorem conv_Iic_bound (A B : Measure ℝ) [SFinite B]
    (hA : ∀ᵐ x ∂A, 0 ≤ x) (hB : ∀ᵐ x ∂B, 0 ≤ x) (t : ℝ) :
    (A ∗ B) (Iic t) ≤ A (Iic t)*B (Iic t) := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic, ← Measure.prod_prod]
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA, Measure.quasiMeasurePreserving_snd.ae hB]
    with z hz hw
  intro h
  change z.1+z.2 ≤ t at h
  exact ⟨(le_add_of_nonneg_right hw).trans h, (le_add_of_nonneg_left hz).trans h⟩

theorem locally_finite_Iic {M : Measure ℝ} (finite : ∀ t, M (Iic t) < ∞) : IsLocallyFiniteMeasure M :=
  ⟨fun t => ⟨Iic (t+1), Iic_mem_nhds (by linarith), finite _⟩⟩

theorem reward_conv (A B : Measure ℝ) [SFinite A] [SFinite B] {g : ℝ → ℝ} (t : ℝ)
    (hi : Integrable (fun s => g (t-s)) (A ∗ B)) :
    reward (A ∗ B) g t = ∫ s, reward B g (t-s) ∂A := by
  simpa only [reward, ← sub_sub] using integral_conv hi

theorem reward_before {A : Measure ℝ} (hn : ∀ᵐ x ∂A, 0 ≤ x) {g : ℝ → ℝ}
    (hg : ∀ x < 0, g x = 0) {t : ℝ} (ht : t < 0) : reward A g t = 0 :=
  integral_eq_zero_of_ae (hn.mono fun _ h => hg _ ((sub_le_self _ h).trans_lt ht))

end LeanQueueingTheory.ContinuousTime.Renewal
