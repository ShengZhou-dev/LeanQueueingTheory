import LeanQueueingTheory.ContinuousTime.KeyRenewal
import LeanQueueingTheory.ContinuousTime.RenewalBiasLimit

/-! # Linear-scale renewal rewards

Convolving a bounded causal reward with the renewal measure has at most
linear growth. Uniform continuity survives after division by the horizon
scale, which permits the harmonic change-of-law argument for a second
convolution with the renewal measure.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory Topology

theorem visits_horizon_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x)
    (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, (visits μ).real (Iic (t+1)) ≤ C*horizonScale t := by
  obtain ⟨a,C,ha,cp,H⟩ := uniform_window_bound μ hp hi hm
  refine ⟨C*(1+a), mul_pos cp (by linarith), ?_⟩
  intro t
  let w := max t 0 + 1
  have hw : 0 ≤ w := add_nonneg (le_max_right ..) zero_le_one
  have sub : Iic (t+1) ≤ᵐ[visits μ] Icc 0 w := (visits_nonneg μ (hp.mono fun _ h => h.le)).mono
    fun _ h hx => ⟨h, hx.trans (add_le_add_left (le_max_left ..) _)⟩
  have h := ENNReal.toReal_mono (ne_top_of_le_ne_top (visits_Iic_lt_top μ hp w).ne (measure_mono Icc_subset_Iic_self)) (measure_mono_ae sub)
  change (visits μ).real (Iic (t+1)) ≤ (visits μ).real (Icc 0 w) at h
  apply h.trans
  have b := H 0 w hw
  rw [zero_add] at b
  apply b.trans
  dsimp only [w, horizonScale]
  have := mul_nonneg (mul_nonneg cp.le ha) (le_max_right t 0)
  nlinarith

theorem causal_reward_integrable {U : Measure ℝ} (finite : ∀ t, U (Iic t) < ∞)
    {p : ℝ → ℝ} (hp : Measurable p) {B : ℝ} (bound : ∀ x, |p x| ≤ B)
    (before : ∀ x < 0, p x = 0) (t : ℝ) : Integrable (fun s => p (t-s)) U := by
  let q := fun s : ℝ => p (t-s)
  have cut : (Iic t).indicator q = q := indicator_eq_self.mpr fun s hs => by
    by_contra e
    exact hs (before _ (sub_neg.mpr (lt_of_not_ge e)))
  change Integrable q U
  rw [← cut, integrable_indicator_iff measurableSet_Iic]
  apply (integrableOn_const (finite t).ne (C := B)).mono' (hp.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact ae_of_all _ fun s => bound (t-s)

private theorem causal_bound {U : Measure ℝ} {q : ℝ → ℝ} {t B : ℝ} (finite : U (Iic t) < ∞)
    (cut : ∀ s ∉ Iic t, q s = 0) (bound : ∀ s, |q s| ≤ B) :
    |∫ s, q s ∂U| ≤ B*U.real (Iic t) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero cut]
  exact norm_setIntegral_le_of_norm_le_const (f := q) (C := B) finite fun s _ => bound s

theorem scaled_reward_regular {U : Measure ℝ} (finite : ∀ t, U (Iic t) < ∞) {C : ℝ}
    (cp : 0 < C) (cap : ∀ t, U.real (Iic (t+1)) ≤ C*horizonScale t)
    {p : ℝ → ℝ} (hp : UniformContinuous p) {B : ℝ} (bound : ∀ x, |p x| ≤ B)
    (before : ∀ x < 0, p x = 0) :
    let f := fun t => reward U p t / horizonScale t
    UniformContinuous f ∧ ∀ x, |f x| ≤ B*C := by
  let J := reward U p
  have bp : 0 ≤ B := (abs_nonneg _).trans (bound 0)
  have est (t : ℝ) : |J t| ≤ (B*C)*horizonScale t := by
    have b := causal_bound (U := U) (q := fun s => p (t-s)) (finite (t+1))
      (fun s h => before _ (by change ¬s ≤ t+1 at h; linarith)) (fun s => bound _)
    exact b.trans ((mul_le_mul_of_nonneg_left (cap t) bp).trans_eq (mul_assoc ..).symm)
  have scale (x y : ℝ) : |horizonScale y - horizonScale x| ≤ |x-y| := by
    simp only [horizonScale, add_sub_add_left_eq_sub]
    rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
    constructor <;> rw [max_le_iff] <;> constructor <;> grind [abs_sub_comm, le_abs_self]
  have hj (x : ℝ) : |J x/horizonScale x| ≤ B*C := by
    rw [abs_div, abs_of_pos (horizonScale_pos _), div_le_iff₀ (horizonScale_pos _)]
    exact est x
  refine ⟨Metric.uniformContinuous_iff.mpr ?_,hj⟩
  intro ε hε
  let η := ε/(2*(C+1))
  let ζ := ε/(2*(B*C+1))
  have ηp : 0 < η := div_pos hε (by positivity)
  have ζp : 0 < ζ := div_pos hε (by positivity)
  obtain ⟨δ,dp,H⟩ := Metric.uniformContinuous_iff.mp hp η ηp
  refine ⟨min δ (min ζ 1), lt_min dp (lt_min ζp zero_lt_one),?_⟩
  intro x y hxy
  obtain ⟨hδ,hh⟩ := lt_min_iff.mp hxy
  obtain ⟨hζ,h1⟩ := lt_min_iff.mp hh
  have close : |x-y| < 1 := h1
  have diff (s : ℝ) : |p (x-s)-p (y-s)| ≤ η := (H (by simpa using hδ : dist (x-s) (y-s) < δ)).le
  have zero (s : ℝ) (hs : s ∉ Iic (x+1)) : p (x-s)-p (y-s) = 0 := by
    change ¬s ≤ x+1 at hs
    rw [before _ (by linarith), before _ (by linarith [(abs_lt.mp close).1]), sub_zero]
  have e : |J x-J y| ≤ (η*C)*horizonScale x := by
    change |(∫ s, p (x-s) ∂U)-(∫ s, p (y-s) ∂U)| ≤ _
    rw [← integral_sub (causal_reward_integrable finite hp.continuous.measurable bound before x)
      (causal_reward_integrable finite hp.continuous.measurable bound before y)]
    exact (causal_bound (finite _) zero diff).trans ((mul_le_mul_of_nonneg_left (cap x) ηp.le).trans_eq (mul_assoc ..).symm)
  have sx := horizonScale_pos x
  have sy := horizonScale_pos y
  have iden : J x/horizonScale x - J y/horizonScale y =
      (J x-J y)/horizonScale x + J y/horizonScale y * ((horizonScale y-horizonScale x)/horizonScale x) := by
    field_simp; ring
  have frac : |(horizonScale y-horizonScale x)/horizonScale x| ≤ ζ := by
    rw [abs_div, abs_of_pos sx, div_le_iff₀ sx]
    apply (scale x y).trans
    change |x-y| < ζ at hζ
    have one : 1 ≤ horizonScale x := by simp [horizonScale]
    exact hζ.le.trans (le_mul_of_one_le_right ζp.le one)
  have first : |(J x-J y)/horizonScale x| ≤ η*C := by
    rw [abs_div,abs_of_pos sx,div_le_iff₀ sx]; exact e
  change |J x/horizonScale x-J y/horizonScale y| < ε
  rw [iden]
  apply (abs_add_le ..).trans_lt
  rw [abs_mul]
  apply (add_le_add first (mul_le_mul (hj y) frac (abs_nonneg _) (mul_nonneg bp cp.le))).trans_lt
  have e₁ : η*(2*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have e₂ : ζ*(2*(B*C+1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

end LeanQueueingTheory.ContinuousTime.Renewal
