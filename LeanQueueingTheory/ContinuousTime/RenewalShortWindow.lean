import LeanQueueingTheory.ContinuousTime.RenewalTransform
import Mathlib.Probability.Moments.Basic

/-! # Small-window moment bounds for delayed renewals -/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν μ : Measure ℝ}

/-- A delayed renewal observed from time zero. The epoch with index zero is
the first arrival. The first gap and all later gaps are jointly independent. -/
structure DelayedStream (P : Measure Ω) (ν μ : Measure ℝ) where
  epochs : Ω → Epochs
  gap : ℕ → Ω → ℝ
  measurable_epochs : ∀ n, Measurable (fun ω => (epochs ω).time n)
  measurable_gap : ∀ i, Measurable (gap i)
  independent : iIndepFun gap P
  first : HasLaw (gap 0) ν P
  later : ∀ j, HasLaw (gap (j+1)) μ P
  cumulative : ∀ j, (fun ω => (epochs ω).time j) =ᵐ[P] fun ω => ∑ i ∈ Finset.range (j+1), gap i ω

namespace DelayedStream
variable (S : DelayedStream P ν μ)

theorem first_epoch : HasLaw (fun ω => (S.epochs ω).time 0) ν P :=
  S.first.congr (by simpa using S.cumulative 0)

private theorem epoch_event_le (hn : ∀ᵐ x ∂ν, 0 ≤ x) (hg : ∀ᵐ x ∂μ, 0 ≤ x) (t : ℝ) (n : ℕ) :
    P {ω | (S.epochs ω).time n ≤ t} ≤ ν (Iic t) * μ (Iic t)^n := by
  let A := fun i => S.gap i ⁻¹' Iic t
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 ≤ S.gap i ω := by
    apply ae_all_iff.mpr
    intro i
    cases i with
    | zero => exact (S.first.ae_iff (p := fun x => 0 ≤ x) (by fun_prop)).mpr hn
    | succ j => exact ((S.later j).ae_iff (p := fun x => 0 ≤ x) (by fun_prop)).mpr hg
  calc
    _ ≤ P (⋂ i ∈ Finset.range (n+1), A i) := by
      apply measure_mono_ae
      filter_upwards [S.cumulative n, hpos] with ω he hp
      intro h
      change ω ∈ ⋂ i ∈ Finset.range (n+1), A i
      simp only [mem_iInter]
      intro i hi
      exact (Finset.single_le_sum (f := fun j => S.gap j ω) (fun j _ => hp j) hi).trans (he ▸ h)
    _ = ∏ i ∈ Finset.range (n+1), P (A i) := S.independent.meas_biInter (fun i _ => ⟨Iic t, measurableSet_Iic, rfl⟩)
    _ = _ := by
      rw [Finset.prod_range_succ']
      have h0 : P (A 0) = ν (Iic t) := S.first.measure_eq (p := fun x => x ≤ t) measurableSet_Iic
      have h1 (j) : P (A (j+1)) = μ (Iic t) := (S.later j).measure_eq (p := fun x => x ≤ t) measurableSet_Iic
      simp [h0,h1,mul_comm]

noncomputable def rawMoment (k : ℕ) (t : ℝ) : ℝ :=
  ∫ ω, ((S.epochs ω).count t : ℝ)^k ∂P

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure P] in
private theorem count_bounds {k : ℕ} (hk : 0 < k) (hn : ∀ᵐ x ∂ν, 0 ≤ x) (hg : ∀ᵐ x ∂μ, 0 ≤ x)
    (t : ℝ) {b : ℝ} (sum : HasSum (fun n : ℕ => (momentJump k n : ℝ)*(cdf μ t)^n) b) :
    Integrable (fun ω => ((S.epochs ω).count t : ℝ)^k) P ∧
      cdf ν t ≤ S.rawMoment k t ∧ S.rawMoment k t ≤ cdf ν t * b := by
  let M := ∫⁻ ω, ((S.epochs ω).count t : ℝ≥0∞)^k ∂P
  have telescope : M = ∑' n, (momentJump k n : ℝ≥0∞) * P {ω | (S.epochs ω).time n ≤ t} := by
    unfold M
    simp_rw [count_telescope _ _ hk]
    let term (i : ℕ) (ω : Ω) : ℝ≥0∞ := ({ω | (S.epochs ω).time i ≤ t} : Set Ω).indicator
      (fun _ => (momentJump k i : ℝ≥0∞)) ω
    change (∫⁻ ω, ∑' i, term i ω ∂P) = _
    have ms (i : ℕ) : MeasurableSet {ω | (S.epochs ω).time i ≤ t} :=
      measurableSet_le (S.measurable_epochs i) measurable_const
    rw [lintegral_tsum (f := term) (fun i => (measurable_const.indicator (ms i)).aemeasurable)]
    exact tsum_congr fun i => lintegral_indicator_const (ms i) _
  have first := S.first_epoch.measure_eq (p := fun x => x ≤ t) measurableSet_Iic
  have lower : ν (Iic t) ≤ M := by
    rw [telescope]
    convert! ENNReal.le_tsum (f := fun n : ℕ => (momentJump k n : ℝ≥0∞) * P {ω | (S.epochs ω).time n ≤ t}) 0 using 1
    simp [momentJump, hk.ne', first]; rfl
  have prob (m : Measure ℝ) [IsProbabilityMeasure m] : m (Iic t) = ENNReal.ofReal (cdf m t) := by
    rw [cdf_eq_real, ofReal_measureReal]
  have cq : 0 ≤ cdf μ t := by rw [cdf_eq_real]; exact measureReal_nonneg
  have cd : 0 ≤ cdf ν t := by rw [cdf_eq_real]; exact measureReal_nonneg
  have upper : M ≤ ENNReal.ofReal (cdf ν t * b) := by
    rw [telescope]
    calc
      _ ≤ ∑' n : ℕ, (momentJump k n : ℝ≥0∞) * (ν (Iic t) * μ (Iic t)^n) :=
        ENNReal.tsum_le_tsum (fun n => mul_le_mul_right (S.epoch_event_le hn hg t n) _)
      _ = ∑' n : ℕ, ENNReal.ofReal (cdf ν t) * ENNReal.ofReal ((momentJump k n : ℝ)*(cdf μ t)^n) := by
        apply tsum_congr
        intro n
        rw [prob ν, prob μ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow cq]
        ac_rfl
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
          (fun n => mul_nonneg (Nat.cast_nonneg (momentJump k n)) (pow_nonneg cq n)) sum.summable,
          sum.tsum_eq, ENNReal.ofReal_mul cd]
  have cm := Epochs.measurable_count S.measurable_epochs (measurable_const (a := t))
  have nn : ∀ᵐ ω ∂P, 0 ≤ ((S.epochs ω).count t : ℝ)^k := ae_of_all _ fun _ => by positivity
  have eq : (∫⁻ ω, ENNReal.ofReal (((S.epochs ω).count t : ℝ)^k) ∂P) = M := by
    simp [M, ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  have int : Integrable (fun ω => ((S.epochs ω).count t : ℝ)^k) P :=
    ⟨((measurable_of_countable (fun n : ℕ => (n:ℝ)^k)).comp cm).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal nn).mpr (eq ▸ upper.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal int nn] at eq
  change ENNReal.ofReal (S.rawMoment k t) = M at eq
  rw [← eq, prob ν] at lower
  rw [← eq] at upper
  have mb : 0 ≤ S.rawMoment k t := integral_nonneg_of_ae nn
  have hb : 0 ≤ b := sum.nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cq n)
  exact ⟨int, (ENNReal.ofReal_le_ofReal_iff mb).mp lower, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg cd hb)).mp upper⟩

private theorem cdf_at_origin (m : Measure ℝ) [IsProbabilityMeasure m] (h : ∀ᵐ x ∂m, 0 < x) :
    Tendsto (fun t => cdf m t) (𝓝[>] 0) (𝓝 0) := by
  have hz : m (Iic 0) = 0 := by simpa only [Iic, ae_iff, not_lt] using h
  have hc : cdf m 0 = 0 := by rw [cdf_eq_real, measureReal_def, hz]; rfl
  simpa only [hc] using ((cdf m).right_continuous 0).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

theorem central_three {X : Ω → ℝ} (h1 : Integrable X P)
    (h2 : Integrable (fun ω => X ω ^ 2) P) (h3 : Integrable (fun ω => X ω ^ 3) P) :
    let m := ∫ ω, X ω ∂P
    centralMoment X 3 P = (∫ ω, X ω ^ 3 ∂P) - 3*m*(∫ ω, X ω ^ 2 ∂P) + 2*m^3 := by
  let m := ∫ ω, X ω ∂P
  have e : (X - fun _ => m)^3 = fun ω => (X ω^3 - (3*m)*X ω^2) + (3*m^2)*X ω - m^3 := by
    ext ω
    simp only [Pi.pow_apply, Pi.sub_apply]
    ring
  dsimp only
  change (∫ ω, (((X - fun _ => m)^3 : Ω → ℝ) ω) ∂P) = _
  rw [e, integral_sub (f := fun ω => (X ω^3 - (3*m)*X ω^2) + (3*m^2)*X ω)
    ((h3.sub (h2.const_mul _)).add (h1.const_mul _)) (integrable_const _),
    integral_add (f := fun ω => X ω^3 - (3*m)*X ω^2) (h3.sub (h2.const_mul _)) (h1.const_mul _),
    integral_sub h3 (h2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  dsimp only [m]
  ring

/-- If positive gaps do not pile up at zero and the first arrival can occur
arbitrarily early, both count indices approach one in short windows. -/
theorem short_window_indices (hn : ∀ᵐ x ∂ν, 0 < x) (hg : ∀ᵐ x ∂μ, 0 < x)
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < cdf ν t) :
    let X := fun t ω => ((S.epochs ω).count t : ℝ)
    Tendsto (fun t => variance (X t) P / S.rawMoment 1 t) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => centralMoment (X t) 3 P / S.rawMoment 1 t) (𝓝[>] 0) (𝓝 1) := by
  let q := fun t => cdf μ t
  let d := fun t => cdf ν t
  let R := S.rawMoment
  let X := fun t ω => ((S.epochs ω).count t : ℝ)
  have q0 := cdf_at_origin μ hg
  have d0 := cdf_at_origin ν hn
  have small := q0.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  have estimates (t : ℝ) (ht : q t < 1) := jump_sums (cdf_nonneg μ t) ht
  have bounds {k : ℕ} (hk : 0 < k) (t : ℝ) {b : ℝ}
      (h : HasSum (fun n : ℕ => (momentJump k n : ℝ)*(q t)^n) b) :=
    S.count_bounds hk (hn.mono fun _ hx => hx.le) (hg.mono fun _ hx => hx.le) t h
  have ratio {k : ℕ} (hk : 0 < k) (f : ℝ → ℝ)
      (hs : ∀ t, q t < 1 → HasSum (fun n : ℕ => (momentJump k n : ℝ)*(q t)^n) (f (q t)))
      (hf : Tendsto f (𝓝 0) (𝓝 1)) :
      Tendsto (fun t => R k t / d t) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf.comp q0)
    · filter_upwards [small, hd] with t ht hp
      exact (one_le_div hp).mpr (bounds hk t (hs t ht)).2.1
    · filter_upwards [small, hd] with t ht hp
      apply (div_le_iff₀ hp).mpr
      change R k t ≤ f (q t) * d t
      rw [mul_comm]
      exact (bounds hk t (hs t ht)).2.2
  have r1 := ratio (k := 1) (by decide) (fun x => 1/(1-x)) (fun t ht => (estimates t ht).1)
    (by simpa using (show ContinuousAt (fun x : ℝ => 1/(1-x)) 0 by fun_prop (disch := norm_num)).tendsto)
  have r2 : Tendsto (fun t => R 2 t/d t) (𝓝[>] 0) (𝓝 1) := by
    apply ratio (by decide) (fun x => (1+x)/(1-x)^2) (fun t ht => (estimates t ht).2.1)
    simpa using (show ContinuousAt (fun x : ℝ => (1+x)/(1-x)^2) 0 by fun_prop (disch := norm_num)).tendsto
  have r3 : Tendsto (fun t => R 3 t/d t) (𝓝[>] 0) (𝓝 1) := by
    apply ratio (by decide) (fun x => (1+4*x+x^2)/(1-x)^3) (fun t ht => (estimates t ht).2.2)
    simpa using (show ContinuousAt (fun x : ℝ => (1+4*x+x^2)/(1-x)^3) 0 by fun_prop (disch := norm_num)).tendsto
  have mpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < R 1 t := by
    filter_upwards [small, hd] with t ht hp
    exact hp.trans_le (bounds (by decide) t (estimates t ht).1).2.1
  have raw0 {k : ℕ} (h : Tendsto (fun t => R k t/d t) (𝓝[>] 0) (𝓝 1)) :
      Tendsto (R k) (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto (fun t => R k t/d t * d t) _ (𝓝 0) by simpa using h.mul d0).congr'
    filter_upwards [hd] with t ht
    exact div_mul_cancel₀ _ ht.ne'
  have relative {k : ℕ} (h : Tendsto (fun t => R k t/d t) (𝓝[>] 0) (𝓝 1)) :
      Tendsto (fun t => R k t / R 1 t) (𝓝[>] 0) (𝓝 1) := by
    apply (show Tendsto (fun t => (R k t / d t) / (R 1 t / d t)) _ (𝓝 1) by
      simpa only [Pi.div_def,div_one] using h.div r1 one_ne_zero).congr'
    filter_upwards [hd, mpos] with t ht hm
    have hdt : d t ≠ 0 := ht.ne'
    field_simp
  have mean (t : ℝ) : (∫ ω, X t ω ∂P) = R 1 t := by simp [X,R,rawMoment]
  constructor
  · apply (show Tendsto (fun t => R 2 t/R 1 t - R 1 t) _ (𝓝 1) by simpa using (relative r2).sub (raw0 r1)).congr'
    filter_upwards [small,mpos] with t ht hm
    have int := (bounds (by decide) t (estimates t ht).2.1).1
    have lp : MemLp (X t) 2 P := (memLp_two_iff_integrable_sq
      (measurable_of_countable (fun n : ℕ => (n:ℝ)) |>.comp (Epochs.measurable_count S.measurable_epochs
        (measurable_const (a := t))) |>.aestronglyMeasurable)).mpr int
    change _ = variance (X t) P / R 1 t
    rw [variance_eq_sub lp, mean]
    change _ = (R 2 t - (R 1 t)^2)/R 1 t
    field_simp
  · apply (show Tendsto (fun t => R 3 t/R 1 t - 3*R 2 t + 2*(R 1 t)^2) _ (𝓝 1) by
      simpa using ((relative r3).sub ((raw0 r2).const_mul 3)).add (((raw0 r1).pow 2).const_mul 2)).congr'
    filter_upwards [small,mpos] with t ht hm
    have s := estimates t ht
    have i1 : Integrable (X t) P := by simpa [X] using (bounds (by decide) t s.1).1
    have h := central_three i1 (bounds (by decide) t s.2.1).1 (bounds (by decide) t s.2.2).1
    dsimp only at h
    change _ = centralMoment (X t) 3 P / R 1 t
    rw [h, mean]
    change _ = (R 3 t - 3*R 1 t*R 2 t + 2*(R 1 t)^3)/R 1 t
    field_simp

/-- Under the textbook equilibrium initialization the positivity of the
first-arrival probability on short positive windows follows from the gap law. -/
theorem equilibrium_short_window_indices (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ)
    (S : DelayedStream P (EquilibriumInterval.residualLaw μ) μ) :
    let X := fun t ω => ((S.epochs ω).count t : ℝ)
    Tendsto (fun t => variance (X t) P / S.rawMoment 1 t) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => centralMoment (X t) 3 P / S.rawMoment 1 t) (𝓝[>] 0) (𝓝 1) := by
  let ν := EquilibriumInterval.residualLaw μ
  let : IsProbabilityMeasure ν := EquilibriumInterval.residual_probability μ hp hi hm
  have hc : cdf ν 0 = 0 := le_antisymm (by
    simpa [ν] using (EquilibriumInterval.residual_bounds μ hp hi hm (t := 0) le_rfl).2) (cdf_nonneg _ _)
  have hr : ∀ᵐ x ∂ν, 0 < x := by
    rw [ae_iff]
    simp only [not_lt]
    change ν (Iic 0) = 0
    rw [← ofReal_cdf, hc, ENNReal.ofReal_zero]
  apply S.short_window_indices hr hp
  filter_upwards [(cdf_at_origin μ hp).eventually_lt_const (by norm_num : (0:ℝ) < 1),
    self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht hpos
  have tail : μ.real (Ioi t) = 1 - cdf μ t := by
    rw [cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  apply lt_of_lt_of_le _ (EquilibriumInterval.residual_bounds μ hp hi hm (le_of_lt hpos)).1
  rw [tail]
  exact div_pos (mul_pos (sub_pos.mpr ht) hpos) hm

end DelayedStream
end LeanQueueingTheory.ContinuousTime.Renewal
