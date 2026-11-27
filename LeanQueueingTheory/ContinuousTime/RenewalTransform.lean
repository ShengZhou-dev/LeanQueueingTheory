import LeanQueueingTheory.ContinuousTime.Epochs
import LeanQueueingTheory.ContinuousTime.EquilibriumScaling
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Probability.HasLaw

/-! # Laplace transforms of delayed renewal counts

Epoch zero is the first arrival after the observation origin. The first gap
may have a different distribution from subsequent iid gaps. All exchanges of
nonnegative integrals and infinite sums use Tonelli, including before we know
that the transforms are finite.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

noncomputable def discount (θ t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-θ * t))

@[fun_prop] theorem measurable_discount (θ : ℝ) : Measurable (discount θ) := by
  unfold discount; fun_prop

/-- Laplace–Stieltjes transform of a gap distribution. -/
noncomputable def gapTransform (μ : Measure ℝ) (θ : ℝ) := ∫⁻ x, discount θ x ∂μ

/-- Ordinary time-Laplace transform of the k-th raw count moment. -/
noncomputable def momentTransform (P : Measure Ω) (e : Ω → Epochs) (k : ℕ) (θ : ℝ) :=
  ∫⁻ t in Ici (0 : ℝ), discount θ t * ∫⁻ ω, ((e ω).count t : ℝ≥0∞) ^ k ∂P

private theorem discount_tail {θ x : ℝ} (hθ : 0 < θ) :
    (∫⁻ t in Ici x, discount θ t) = ENNReal.ofReal (1 / θ) * discount θ x := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  unfold discount
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) x)
    (ae_of_all _ fun t => (exp_pos _).le), integral_exp_mul_Ioi (neg_lt_zero.mpr hθ),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def momentJump (k n : ℕ) := (n + 1) ^ k - n ^ k

theorem count_telescope (e : Epochs) (t : ℝ) {k : ℕ} (hk : 0 < k) :
    (e.count t : ℝ≥0∞) ^ k =
      ∑' n, ((Ici (e.time n)).indicator (fun _ => (momentJump k n : ℝ≥0∞)) t) := by
  classical
  have iff_lt (n : ℕ) : e.time n ≤ t ↔ n < e.count t := by
    simpa only [not_lt, not_le] using (e.count_le t n).not.symm
  have hout (i : ℕ) (hi : i ∉ Finset.range (e.count t)) : t ∉ Ici (e.time i) :=
    fun h => hi (Finset.mem_range.mpr ((iff_lt i).mp h))
  rw [tsum_eq_sum (s := Finset.range (e.count t)) (fun i hi =>
    indicator_of_notMem (hout i hi) (fun _ => (momentJump k i : ℝ≥0∞)))]
  rw [Finset.sum_congr rfl (fun i hi => indicator_of_mem
    (show t ∈ Ici (e.time i) from (iff_lt i).mpr (Finset.mem_range.mp hi)) (fun _ => (momentJump k i : ℝ≥0∞)))]
  norm_cast
  simpa [momentJump, zero_pow hk.ne'] using
    (Finset.sum_range_tsub (f := fun i : ℕ => i ^ k) (fun _ _ h => Nat.pow_le_pow_left h k) (e.count t)).symm

/-- Transform any locally finite stream by summing the discounted event epochs. -/
theorem momentTransform_epochs [IsProbabilityMeasure P] (e : Ω → Epochs)
    (he : ∀ n, Measurable (fun ω => (e ω).time n)) (hstart : ∀ᵐ ω ∂P, 0 ≤ (e ω).time 0)
    {k : ℕ} (hk : 0 < k) {θ : ℝ} (hθ : 0 < θ) :
    momentTransform P e k θ = ENNReal.ofReal (1 / θ) *
      ∑' n : ℕ, (momentJump k n : ℝ≥0∞) * ∫⁻ ω, discount θ ((e ω).time n) ∂P := by
  let term (n : ℕ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
    (Ici ((e ω).time n)).indicator (fun _ => (momentJump k n : ℝ≥0∞)) t
  have joint (n : ℕ) : Measurable (Function.uncurry (term n)) :=
    measurable_const.indicator (measurableSet_le ((he n).comp measurable_snd) measurable_fst)
  have swap (n : ℕ) : (∫⁻ t in Ici (0 : ℝ), discount θ t * ∫⁻ ω, term n t ω ∂P) =
      ENNReal.ofReal (1 / θ) * ((momentJump k n : ℝ≥0∞) * ∫⁻ ω, discount θ ((e ω).time n) ∂P) := by
    have distribute (t : ℝ) := (lintegral_const_mul (μ := P) (discount θ t) ((joint n).of_uncurry_left (x := t))).symm
    simp_rw [distribute]
    rw [lintegral_lintegral_swap (f := fun t ω => discount θ t * term n t ω)
      (((measurable_discount θ).comp measurable_fst).mul (joint n)).aemeasurable]
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (momentJump k n)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [hstart] with ω hω
    have hx := hω.trans ((e ω).ordered.monotone (Nat.zero_le n))
    have inner (t : ℝ) : discount θ t * term n t ω =
        (Ici ((e ω).time n)).indicator (fun t => (momentJump k n : ℝ≥0∞) * discount θ t) t := by
      by_cases h : t ∈ Ici ((e ω).time n) <;> simp [term, h, mul_comm]
    simp_rw [inner]
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (Ici_subset_Ici.mpr hx), lintegral_const_mul _ (measurable_discount θ), discount_tail hθ]
    ac_rfl
  unfold momentTransform
  simp_rw [count_telescope _ _ hk]
  change (∫⁻ t in Ici (0 : ℝ), discount θ t * ∫⁻ ω, ∑' n, term n t ω ∂P) = _
  simp_rw [lintegral_tsum (fun n => ((joint n).of_uncurry_left).aemeasurable), ← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (f := fun n t => discount θ t * ∫⁻ ω, term n t ω ∂P)
    (fun n => ((measurable_discount θ).mul ((joint n).lintegral_prod_right (ν := P))).aemeasurable)]
  exact tsum_congr swap

/-- The real-valued transform is finite for nonnegative lifetimes. -/
noncomputable def gapLST (μ : Measure ℝ) (θ : ℝ) := ∫ x, exp (-θ * x) ∂μ

private theorem discount_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hn : ∀ᵐ x ∂μ, 0 ≤ x) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun x => exp (-θ * x)) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
  filter_upwards [hn] with x hx
  simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) hx))

theorem gapTransform_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hn : ∀ᵐ x ∂μ, 0 ≤ x) {θ : ℝ} (hθ : 0 ≤ θ) :
    gapTransform μ θ = ENNReal.ofReal (gapLST μ θ) :=
  (ofReal_integral_eq_lintegral_ofReal (discount_integrable μ hn hθ)
    (ae_of_all _ fun _ => (exp_pos _).le)).symm

theorem gapLST_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x)
    {θ : ℝ} (hθ : 0 < θ) : 0 < gapLST μ θ ∧ gapLST μ θ < 1 := by
  have hi := discount_integrable μ (hp.mono fun _ h => h.le) hθ.le
  have hd : ∀ᵐ x ∂μ, 0 < 1 - exp (-θ * x) := hp.mono fun x hx =>
    sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hθ) hx))
  have hs : μ (Function.support (fun x => 1 - exp (-θ * x))) = 1 := by
    apply (mem_ae_iff_prob_eq_one (s := Function.support (fun x : ℝ => 1 - exp (-θ * x)))
      (measurableSet_support (show Measurable (fun x : ℝ => 1 - exp (-θ*x)) by fun_prop))).mp
    exact hd.mono fun _ h => h.ne'
  have h := (integral_pos_iff_support_of_nonneg_ae (hd.mono fun _ hx => hx.le)
    ((integrable_const (1 : ℝ)).sub hi)).mpr (by rw [hs]; norm_num)
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at h
  exact ⟨integral_exp_pos hi, sub_pos.mp h⟩

private theorem residual_slice {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    (∫⁻ u in Ico 0 x, discount θ (x-u)) = ENNReal.ofReal ((1-exp (-θ*x))/θ) := by
  have hc : Continuous (fun u : ℝ => exp (-θ * (x-u))) := by fun_prop
  unfold discount
  rw [restrict_Ico_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc (ae_of_all _ fun _ => (exp_pos _).le),
    ← intervalIntegral.integral_of_le hx]
  congr 1
  have hd (u : ℝ) : HasDerivAt (fun y : ℝ => exp (-θ*(x-y))/θ) (exp (-θ*(x-u))) u := by
    convert! ((((hasDerivAt_id u).const_sub x).const_mul (-θ)).exp.div_const θ) using 1
    simp only [id_eq]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable ..)]
  simp; ring

/-- The transform of the actual equilibrium delay, obtained by averaging the
remaining lifetime over positions inside each length-biased interval. -/
theorem residual_transform_of_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) {θ : ℝ} (hθ : 0 < θ) :
    gapTransform (EquilibriumInterval.residualLaw μ) θ =
      ENNReal.ofReal ((1 - gapLST μ θ) / (θ * ∫ x, x ∂μ)) := by
  let D := EquilibriumInterval.region
  have hD : MeasurableSet D := (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)
  have mass := EquilibriumInterval.mass_eq_mean μ hp hi
  rw [EquilibriumInterval.occupation, Measure.restrict_apply_univ] at mass
  unfold gapTransform EquilibriumInterval.residualLaw
  rw [lintegral_map (measurable_discount θ) (by fun_prop), EquilibriumInterval.joint, ProbabilityTheory.cond,
    lintegral_smul_measure, smul_eq_mul, mass]
  let f := fun z : ℝ × ℝ => discount θ (z.2 - z.1)
  change _ * (∫⁻ z in D, f z ∂volume.prod μ) = _
  rw [← lintegral_indicator hD, lintegral_prod_symm' _ ((show Measurable f by fun_prop).indicator hD)]
  have hslice (x : ℝ) (hx : 0 ≤ x) : (∫⁻ u, D.indicator f (u,x)) =
      ENNReal.ofReal ((1-exp (-θ*x))/θ) := by
    have eq (u : ℝ) : D.indicator f (u,x) = (Ico 0 x).indicator (fun y => discount θ (x-y)) u := by
      by_cases h : u ∈ Ico 0 x
      · rw [indicator_of_mem (show (u,x) ∈ D from h), indicator_of_mem h]
      · rw [indicator_of_notMem (show (u,x) ∉ D from h), indicator_of_notMem h]
    simp_rw [eq]
    rw [lintegral_indicator measurableSet_Ico, residual_slice hθ hx]
  rw [lintegral_congr_ae (hp.mono fun x hx => hslice x hx)]
  have hg := discount_integrable μ hp hθ.le
  have hnon : ∀ᵐ x ∂μ, 0 ≤ (1-exp (-θ*x))/θ := hp.mono fun x hx =>
    div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [mul_nonneg hθ.le hx]))) hθ.le
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => (1-exp (-θ*x))/θ)
    (((integrable_const (1 : ℝ)).sub hg).div_const _) hnon,
    integral_div, integral_sub (integrable_const _) hg, integral_const, probReal_univ, one_smul]
  rw [← ENNReal.ofReal_inv_of_pos hm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]
  congr 1
  unfold gapLST
  ring

theorem residual_transform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) {θ : ℝ} (hθ : 0 < θ) :
    gapTransform (EquilibriumInterval.residualLaw μ) θ =
      ENNReal.ofReal ((1 - gapLST μ θ) / (θ * ∫ x, x ∂μ)) :=
  residual_transform_of_nonneg μ (hp.mono fun _ h => h.le) hi hm hθ

/-- Independence of the delays factors each epoch transform. -/
theorem delayed_epoch_transform (e : Ω → Epochs) (X : ℕ → Ω → ℝ)
    (meas : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    {ν μ : Measure ℝ} (first : HasLaw (X 0) ν P) (later : ∀ n, HasLaw (X (n+1)) μ P)
    (epoch : ∀ n, (fun ω => (e ω).time n) =ᵐ[P] fun ω => ∑ i ∈ Finset.range (n+1), X i ω)
    (n : ℕ) (θ : ℝ) :
    (∫⁻ ω, discount θ ((e ω).time n) ∂P) = gapTransform ν θ * gapTransform μ θ ^ n := by
  let Z (i : ℕ) := discount θ ∘ X i
  have eq : (fun ω => discount θ ((e ω).time n)) =ᵐ[P] fun ω => ∏ i ∈ Finset.range (n+1), Z i ω := by
    filter_upwards [epoch n] with ω h
    simp only [h, discount, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
      (fun _ _ => (exp_pos _).le), Z, Function.comp_apply]
  rw [lintegral_congr_ae eq, lintegral_prod_eq_prod_lintegral_of_indepFun _ Z
    (ind.comp (fun _ => discount θ) (fun _ => measurable_discount θ))
    (fun i => (measurable_discount θ).comp (meas i)), Finset.prod_range_succ']
  have h0 : (∫⁻ ω, Z 0 ω ∂P) = gapTransform ν θ :=
    first.lintegral_comp (measurable_discount θ).aemeasurable
  have hs (i : ℕ) : (∫⁻ ω, Z (i+1) ω ∂P) = gapTransform μ θ :=
    (later i).lintegral_comp (measurable_discount θ).aemeasurable
  simp [h0, hs, mul_comm]

private theorem momentJump_cast (k n : ℕ) :
    (momentJump k n : ℝ) = ((n:ℝ)+1)^k - (n:ℝ)^k := by
  unfold momentJump
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ n) k)]
  push_cast
  rfl

theorem jump_sums {q : ℝ} (hq : 0 ≤ q) (hlt : q < 1) :
    HasSum (fun n : ℕ => (momentJump 1 n : ℝ)*q^n) (1/(1-q)) ∧
    HasSum (fun n : ℕ => (momentJump 2 n : ℝ)*q^n) ((1+q)/(1-q)^2) ∧
    HasSum (fun n : ℕ => (momentJump 3 n : ℝ)*q^n) ((1+4*q+q^2)/(1-q)^3) := by
  have norm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hlt
  have h0 := hasSum_geometric_of_lt_one hq hlt
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 norm
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 norm
  simp only [Nat.choose_one_right, Nat.cast_succ] at h1
  have ne := (sub_pos.mpr hlt).ne'
  refine ⟨?_, ?_, ?_⟩
  · simpa [momentJump_cast, one_div] using h0
  · convert! (h1.mul_left 2).sub h0 using 1
    · funext n; rw [momentJump_cast]; ring
    · field_simp; ring
  · convert! ((h2.mul_left 6).sub (h1.mul_left 6)).add h0 using 1
    · funext n; rw [momentJump_cast, Nat.cast_choose_two]; push_cast; ring
    · field_simp; ring

/-- Equations (2.2.7)–(2.2.9). The origin has the equilibrium residual delay.
Subsequent independent gaps have a common strictly positive finite-mean law. -/
theorem equilibrium_moment_transforms [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ)
    (e : Ω → Epochs) (he : ∀ n, Measurable (fun ω => (e ω).time n))
    (hstart : ∀ᵐ ω ∂P, 0 ≤ (e ω).time 0)
    (X : ℕ → Ω → ℝ) (meas : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (first : HasLaw (X 0) (EquilibriumInterval.residualLaw μ) P)
    (later : ∀ n, HasLaw (X (n+1)) μ P)
    (epoch : ∀ n, (fun ω => (e ω).time n) =ᵐ[P] fun ω => ∑ i ∈ Finset.range (n+1), X i ω)
    {θ : ℝ} (hθ : 0 < θ) :
    let q := gapLST μ θ
    let rate := 1 / ∫ x, x ∂μ
    momentTransform P e 1 θ = ENNReal.ofReal (rate/θ^2) ∧
    momentTransform P e 2 θ = ENNReal.ofReal (rate/θ^2 * ((1+q)/(1-q))) ∧
    momentTransform P e 3 θ = ENNReal.ofReal (rate/θ^2 * ((1+4*q+q^2)/(1-q)^2)) := by
  let q := gapLST μ θ
  let m := ∫ x, x ∂μ
  have bounds := gapLST_bounds μ hp hθ
  have hn : 1-q ≠ 0 := (sub_pos.mpr bounds.2).ne'
  have sum := jump_sums bounds.1.le bounds.2
  have transfer {k : ℕ} (hk : 0 < k) {a : ℝ} (hs : HasSum (fun n : ℕ => (momentJump k n : ℝ)*q^n) a) :
      momentTransform P e k θ = ENNReal.ofReal ((1/θ)*((1-q)/(θ*m))*a) := by
    rw [momentTransform_epochs e he hstart hk hθ]
    simp_rw [delayed_epoch_transform e X meas ind first later epoch _ θ,
      residual_transform μ hp hi hm hθ, gapTransform_eq μ (hp.mono fun _ h => h.le) hθ.le]
    have nn : 0 ≤ (1-q)/(θ*m) := div_nonneg (sub_nonneg.mpr bounds.2.le) (mul_nonneg hθ.le hm.le)
    have lift (n : ℕ) : (momentJump k n : ℝ≥0∞) *
        (ENNReal.ofReal ((1-q)/(θ*m)) * ENNReal.ofReal q ^ n) =
        ENNReal.ofReal ((1-q)/(θ*m)) * ENNReal.ofReal ((momentJump k n : ℝ)*q^n) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow bounds.1.le, ENNReal.ofReal_natCast]
      ac_rfl
    change ENNReal.ofReal (1/θ) * (∑' n : ℕ, (momentJump k n : ℝ≥0∞) *
      (ENNReal.ofReal ((1-q)/(θ*m)) * ENNReal.ofReal q ^ n)) = _
    simp_rw [lift]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (f := fun n : ℕ => (momentJump k n : ℝ)*q^n)
      (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg bounds.1.le n)) hs.summable, hs.tsum_eq]
    rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) nn), ENNReal.ofReal_mul (by positivity), mul_assoc]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [transfer (by decide) sum.1]; congr 1; change (1/θ)*((1-q)/(θ*m))*(1/(1-q)) = (1/m)/θ^2
    field_simp
  · rw [transfer (by decide) sum.2.1]; congr 1
    change (1/θ)*((1-q)/(θ*m))*((1+q)/(1-q)^2) = (1/m)/θ^2*((1+q)/(1-q))
    field_simp
  · rw [transfer (by decide) sum.2.2]; congr 1
    change (1/θ)*((1-q)/(θ*m))*((1+4*q+q^2)/(1-q)^3) = (1/m)/θ^2*((1+4*q+q^2)/(1-q)^2)
    field_simp

end LeanQueueingTheory.ContinuousTime.Renewal
