import LeanQueueingTheory.ContinuousTime.RenewalTranslate
import LeanQueueingTheory.ContinuousTime.RenewalWindow
import LeanQueueingTheory.ContinuousTime.RenewalCountMeasure

/-! # Key renewal theorem for continuous compactly supported rewards -/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory Topology ENNReal

noncomputable def reward (U : Measure ℝ) (g : ℝ → ℝ) (t : ℝ) := ∫ s, g (t-s) ∂U

private theorem compact_radius {g : ℝ → ℝ} (h : HasCompactSupport g) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x, g x ≠ 0 → |x| ≤ r := by
  obtain ⟨r,H⟩ := h.isCompact.isBounded.exists_norm_le
  exact ⟨max r 0, le_max_right .., fun x hx => (H x (subset_tsupport g hx)).trans (le_max_left ..)⟩

theorem compact_reward_integrable (U : Measure ℝ) [IsLocallyFiniteMeasure U] {g : ℝ → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) (t : ℝ) :
    Integrable (fun s => g (t-s)) U := by
  obtain ⟨r,_,H⟩ := compact_radius hc
  apply (hg.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Icc (t-r) (t+r)) isCompact_Icc
  intro s hs
  by_contra e
  have h := abs_le.mp (H (t-s) e)
  exact hs ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem window_integral_bound (U : Measure ℝ) [IsLocallyFiniteMeasure U]
    {q : ℝ → ℝ} {z r B : ℝ} (cut : ∀ s ∉ Icc (z-r) (z+r), q s = 0) (bound : ∀ s, |q s| ≤ B) :
    |∫ s, q s ∂U| ≤ B * U.real (Icc (z-r) (z+r)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero cut]
  exact norm_setIntegral_le_of_norm_le_const (f := q) (C := B) isCompact_Icc.measure_lt_top (fun s _ => bound s)

theorem compact_reward_regular (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ)
    {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    UniformContinuous (reward (visits μ) g) ∧ ∃ B, ∀ t, |reward (visits μ) g t| ≤ B := by
  let U := visits μ
  let : IsLocallyFiniteMeasure U := visits_locally_finite μ hp
  obtain ⟨r,hr,supp⟩ := compact_radius hc
  obtain ⟨A,bound⟩ := (hc.isCompact_range hg).isBounded.exists_norm_le
  have hA : 0 ≤ A := (abs_nonneg _).trans (bound (g 0) (mem_range_self 0))
  obtain ⟨a,C,ha,hC,wind⟩ := uniform_window_bound μ hp hi hm
  let W := C*(2*(r+1)+a)
  have Wp : 0 < W := mul_pos hC (by linarith)
  have cap (z : ℝ) : U.real (Icc (z-(r+1)) (z+(r+1))) ≤ W := by
    convert! wind (z-(r+1)) (2*(r+1)) (by linarith) using 3
    ring
  have cut (t z : ℝ) (hd : |t-z| ≤ 1) (s : ℝ) (hs : s ∉ Icc (z-(r+1)) (z+(r+1))) :
      g (t-s) = 0 := by
    by_contra e
    have h := abs_le.mp (supp (t-s) e)
    obtain ⟨lo,up⟩ := abs_le.mp hd
    exact hs ⟨by linarith [h.2], by linarith [h.1]⟩
  constructor
  · rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hg)
      (ε/(2*W)) (div_pos hε (by positivity))
    refine ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
    intro x y hxy
    have small := lt_min_iff.mp hxy
    have hd : |y-x| ≤ 1 := by simpa [Real.dist_eq, abs_sub_comm] using small.1.le
    have E (s : ℝ) : |g (x-s)-g (y-s)| ≤ ε/(2*W) := (H (by simpa using small.2 :
      dist (x-s) (y-s) < δ)).le
    rw [Real.dist_eq, reward, reward,
      ← integral_sub (compact_reward_integrable U hg hc x) (compact_reward_integrable U hg hc y)]
    calc
      _ ≤ _ := window_integral_bound U (z := x) (r := r+1) (B := ε/(2*W))
        (fun s hs => by rw [cut x x (by simp) s hs, cut y x hd s hs, sub_zero]) E
      _ ≤ (ε/(2*W))*W := mul_le_mul_of_nonneg_left (cap x) (by positivity)
      _ < ε := by field_simp; linarith
  · refine ⟨A*W, fun t => ?_⟩
    exact (window_integral_bound U (cut t t (by simp)) (fun s => bound _ (mem_range_self (t-s)))).trans
      (mul_le_mul_of_nonneg_left (cap t) hA)

theorem visits_equation (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    visits μ = Measure.dirac 0 + μ ∗ visits μ := by
  ext A hA
  rw [Measure.add_apply, Measure.conv_comm, visits, sum_conv, Measure.sum_apply _ hA,
    Measure.sum_apply _ hA, tsum_eq_zero_add' (f := fun n => epochWithOrigin μ n A) ENNReal.summable]
  exact congrArg (_ + ·) (tsum_congr (fun n => congrArg (fun M : Measure ℝ => M A) (epochWithOrigin_succ μ n)))

/-- A genuine compact-test key renewal theorem with only a finite positive
mean and nonarithmetic gaps. -/
theorem key_renewal_compact (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ)
    (hn : Nonarithmetic μ) {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (reward (visits μ) g) atTop (𝓝 ((∫ x, x ∂μ)⁻¹ * ∫ x, g x)) := by
  let U := visits μ
  let R := EquilibriumInterval.residualLaw μ
  let c := (ENNReal.ofReal (∫ x, x ∂μ))⁻¹
  let : IsLocallyFiniteMeasure U := visits_locally_finite μ hp
  let : IsProbabilityMeasure R := EquilibriumInterval.residual_probability μ hp hi hm
  obtain ⟨hu,B,bound⟩ := compact_reward_regular μ hp hi hm hg hc
  obtain ⟨r,_,supp⟩ := compact_radius hc
  apply nonarithmetic_reward_limit μ R hn hu bound
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop r] with t ht
    have hU : U = Measure.dirac 0 + μ ∗ U := visits_equation μ
    have hI := compact_reward_integrable U hg hc t
    have hdom : μ ∗ U ≤ U := (Measure.le_add_left (le_refl (μ ∗ U))).trans_eq hU.symm
    have hcI := hI.mono_measure hdom
    have eq := congrArg (fun M : Measure ℝ => ∫ s, g (t-s) ∂M) hU
    simp only [integral_add_measure (integrable_dirac enorm_lt_top) hcI,
      integral_dirac, sub_zero, integral_conv hcI, ← sub_sub] at eq
    have hz : g t = 0 := by by_contra e; exact (not_le_of_gt ht) ((le_abs_self t).trans (supp t e))
    simp only [hz, zero_add] at eq
    change 0 = (∫ s, g (t-s) ∂U) - ∫ y, ∫ s, g (t-y-s) ∂U ∂μ
    exact (sub_eq_zero.mpr eq).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop r] with t ht
    have hR : R ∗ U = c • volume.restrict (Ici 0) := (Measure.conv_comm R U).trans (equilibrium_intensity μ hp hi hm)
    have int : Integrable (fun s => g (t-s)) (R ∗ U) := by
      rw [hR]
      exact ((compact_reward_integrable volume hg hc t).restrict).smul_measure
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne')
    have eq := integral_conv int
    rw [hR, integral_smul_measure, smul_eq_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ici (0:ℝ)) (f := fun s : ℝ => g (t-s)) (fun s hs => by
        by_contra e
        have h := (le_abs_self (t-s)).trans (supp _ e)
        change ¬0 ≤ s at hs
        linarith), integral_sub_left_eq_self] at eq
    simpa only [reward, ← sub_sub, c, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le] using eq

end LeanQueueingTheory.ContinuousTime.Renewal
