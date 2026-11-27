import LeanQueueingTheory.ContinuousTime.RenewalAtTime

/-! # Ordinary renewal recurrence times at a deterministic observation time

Under a nonarithmetic law with finite positive mean, both the age and the
forward recurrence time converge in distribution to the equilibrium residual
law. No density or higher moment of the gap is required.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory Topology ENNReal

/-- Admissible ages for a given containing gap length. -/
def ageSection (A : Set (ℝ × ℝ)) (u : ℝ) := (fun y : ℝ => (y,u)) ⁻¹' (A ∩ EquilibriumInterval.region)

namespace DelayedStream
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DelayedStream P μ μ)

/-- Limit for measurable events of the age and the containing interval
length whose age section is an interval up to endpoint choices. -/
theorem containing_limit (hp : ∀ᵐ u ∂μ, 0 < u) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) (hn : Nonarithmetic μ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {w : ℝ → ℝ} (width : ∀ u, 0 ≤ u → ∃ a b : ℝ, a ≤ b ∧ b-a = w u ∧
      Ioo a b ⊆ ageSection A u ∧ ageSection A u ⊆ Icc a b) :
    Tendsto (fun t => P.real {ω | ((S.epochs ω).age t,
      (S.epochs ω).age t+(S.epochs ω).residualLifetime t) ∈ A}) atTop
      (𝓝 ((∫ x, x ∂μ)⁻¹ * ∫ u, w u ∂μ)) := by
  let U := visits μ
  let M := lagMeasure U
  let : IsLocallyFiniteMeasure U := visits_locally_finite μ hp
  let c := (∫ x, x ∂μ)⁻¹
  have reg : MeasurableSet EquilibriumInterval.region :=
    (measurableSet_le measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  have joint := hA.inter reg
  have sub (u : ℝ) : ageSection A u ⊆ Icc 0 u := fun y hy => ⟨hy.2.1, hy.2.2.le⟩
  have fin (t u : ℝ) : M t (ageSection A u) < ∞ := (measure_mono (sub u)).trans_lt isCompact_Icc.measure_lt_top
  have meas (t : ℝ) : Measurable (fun u => M t (ageSection A u)) := measurable_measure_prodMk_right joint
  have eq (t : ℝ) (ht : 0 ≤ t) :
      P.real {ω | ((S.epochs ω).age t, (S.epochs ω).age t+(S.epochs ω).residualLifetime t) ∈ A} =
        ∫ u, (M t).real (ageSection A u) ∂μ := by
    simp only [measureReal_def, S.containing_law ht hA, Measure.prod_apply_symm joint]
    exact (integral_toReal (meas t).aemeasurable (ae_of_all _ (fin t))).symm
  obtain ⟨a,C,_,hc,cap⟩ := uniform_window_bound μ hp hi hm
  have bound (t u : ℝ) (hu : 0 ≤ u) : (M t).real (ageSection A u) ≤ C*(u+a) := by
    apply (measureReal_mono (sub u) isCompact_Icc.measure_lt_top.ne).trans
    rw [show M t = U.map (fun s => t-s) from rfl, map_measureReal_apply (by fun_prop) measurableSet_Icc]
    have h : (fun s : ℝ => t-s) ⁻¹' Icc 0 u = Icc (t-u) t := by ext; simp
    rw [h]
    simpa using cap (t-u) u hu
  have limits (u : ℝ) (hu : 0 ≤ u) : Tendsto (fun t => (M t).real (ageSection A u)) atTop (𝓝 (c*w u)) := by
    obtain ⟨a,b,hab,hw,hl,hr⟩ := width u hu
    rw [← hw]
    exact blackwell_lag μ hp hi hm hn hab hl hr
  have H := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop (α := ℝ))
    (F := fun t u => (M t).real (ageSection A u)) (f := fun u => c*w u) (fun u => C*(u+a))
    (Eventually.of_forall fun t => (meas t).ennreal_toReal.aestronglyMeasurable)
    (Eventually.of_forall fun t => hp.mono fun u hu => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using bound t u hu.le)
    ((hi.add (integrable_const a)).const_mul C)
    (hp.mono fun u hu => limits u hu.le)
  rw [integral_const_mul] at H
  exact H.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (eq t ht).symm)

/-- The deterministic-time form of textbook theorem 2.4, at every real CDF
threshold and with ordinary initialization. -/
theorem ordinary_recurrence_cdfs (hp : ∀ᵐ u ∂μ, 0 < u) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) (hn : Nonarithmetic μ) (x : ℝ) :
    let H := (∫⁻ u in Icc 0 x, μ (Ioi u)).toReal / (∫ u, u ∂μ)
    Tendsto (fun t => cdf (P.map (fun ω => (S.epochs ω).age t)) x) atTop (𝓝 H) ∧
      Tendsto (fun t => cdf (P.map (fun ω => (S.epochs ω).residualLifetime t)) x) atTop (𝓝 H) := by
  let cap := max x 0
  let w := fun u : ℝ => min cap u
  let age := (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Iic x
  let res := (fun z : ℝ × ℝ => z.2-z.1) ⁻¹' Iic x
  have width (A : Set (ℝ × ℝ)) (h : A = age ∨ A = res) (u : ℝ) (hu : 0 ≤ u) :
      ∃ a b : ℝ, a ≤ b ∧ b-a = w u ∧ Ioo a b ⊆ ageSection A u ∧ ageSection A u ⊆ Icc a b := by
    by_cases hx : x < 0
    · refine ⟨0,0,le_rfl,by simp [w,cap,max_eq_right hx.le,min_eq_left hu],by simp,?_⟩
      intro y hy
      obtain ⟨cond, l, r⟩ := hy
      rcases h with rfl | rfl
      · change y ≤ x at cond
        exfalso; linarith
      · change u-y ≤ x at cond
        exfalso; linarith
    have hx' := le_of_not_gt hx
    have cw : w u = min x u := by simp [w,cap,max_eq_left hx']
    rcases h with rfl | rfl
    · refine ⟨0,min x u,le_min hx' hu,by simp [cw],?_,?_⟩
      · intro y hy
        exact ⟨hy.2.le.trans (min_le_left ..), hy.1.le, hy.2.trans_le (min_le_right ..)⟩
      · intro y hy
        exact ⟨hy.2.1, le_min hy.1 hy.2.2.le⟩
    · refine ⟨max 0 (u-x),u,max_le hu (sub_le_self _ hx'),by rw [cw]; grind,?_,?_⟩
      · intro y hy
        have hmax := (le_max_right 0 (u-x)).trans hy.1.le
        exact ⟨by change u-y ≤ x; linarith, (le_max_left ..).trans hy.1.le, hy.2⟩
      · intro y hy
        have e : u-y ≤ x := hy.1
        exact ⟨max_le hy.2.1 (by linarith), hy.2.2.le⟩
  have A := S.containing_limit hp hi hm hn (A := age) (measurable_fst measurableSet_Iic)
    (width age (Or.inl rfl))
  have B := S.containing_limit hp hi hm hn (A := res) ((measurable_snd.sub measurable_fst) measurableSet_Iic)
    (width res (Or.inr rfl))
  have E : (∫ u, w u ∂μ) = (∫⁻ u in Icc 0 x, μ (Ioi u)).toReal := by
    by_cases hx : 0 ≤ x
    · simpa only [w,cap,max_eq_left hx] using EquilibriumInterval.expected_clipped_gap μ (hp.mono fun _ h => h.le) hi hx
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hx)]
      have hz : w =ᵐ[μ] 0 := hp.mono fun _ h => by simp [w,cap,max_eq_right (le_of_not_ge hx),min_eq_left h.le]
      simp [integral_congr_ae hz]
  rw [E, ← div_eq_inv_mul] at A B
  dsimp only
  constructor
  · apply A.congr
    intro t
    let := Measure.isProbabilityMeasure_map (μ := P) (S.measurable_age t).aemeasurable
    rw [cdf_eq_real, map_measureReal_apply (S.measurable_age t) measurableSet_Iic]
    rfl
  · apply B.congr
    intro t
    let := Measure.isProbabilityMeasure_map (μ := P) (S.measurable_residual t).aemeasurable
    rw [cdf_eq_real, map_measureReal_apply (S.measurable_residual t) measurableSet_Iic]
    congr 1
    ext ω
    change (S.epochs ω).age t + (S.epochs ω).residualLifetime t - (S.epochs ω).age t ≤ x ↔ _
    simp [mem_preimage, mem_Iic]

end DelayedStream
end LeanQueueingTheory.ContinuousTime.Renewal
