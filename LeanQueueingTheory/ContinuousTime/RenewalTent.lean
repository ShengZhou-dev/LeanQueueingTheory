import LeanQueueingTheory.ContinuousTime.CausalReward
import LeanQueueingTheory.ContinuousTime.RenewalPairLimit

/-! # Averaging mixed differences of the positive-part function

Two independent delays turn a ramp into a compact test with a width and
height controlled by the delays. Both the single and double renewal
convolutions can therefore be compared without a nonarithmetic hypothesis.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal Topology

def ramp (t : ℝ) := max t 0

theorem causal_ramp : Causal ramp :=
  ⟨continuous_id.max continuous_const, fun _ ht => max_eq_right ht.le⟩

def mixed (f : ℝ → ℝ) (r s t : ℝ) := (f t-f (t-r))-(f (t-s)-f (t-(r+s)))

theorem mixed_causal {f : ℝ → ℝ} (hf : Causal f) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Causal (mixed f r s) := (hf.sub (hf.shift hr)).sub ((hf.shift hs).sub (hf.shift (add_nonneg hr hs)))

theorem mixed_reward {M : Measure ℝ} (hM : HalfLine M) {f : ℝ → ℝ} (hf : Causal f)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (t : ℝ) :
    reward M (mixed f r s) t = mixed (reward M f) r s t := by
  unfold mixed
  rw [hM.reward_sub (hf.sub (hf.shift hr)) ((hf.shift hs).sub (hf.shift (add_nonneg hr hs))),
    hM.reward_sub hf (hf.shift hr), hM.reward_sub (hf.shift hs) (hf.shift (add_nonneg hr hs))]
  simp only [reward_shift]

private theorem tent_zero {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : t ∉ Icc 0 (r+s)) :
    mixed ramp r s t = 0 := by
  simp only [mixed,ramp,mem_Icc] at *
  grind

private theorem tent_bound {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (t : ℝ) :
    |mixed ramp r s t| ≤ r := by
  simp only [mixed,ramp,abs_le]
  grind

theorem tent_window {M : Measure ℝ} (hM : HalfLine M) {a C : ℝ}
    (cap : ∀ z w : ℝ, 0 ≤ w → M.real (Icc z (z+w)) ≤ C*(w+a))
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (t : ℝ) :
    |reward M (mixed ramp r s) t| ≤ r*(C*(r+s+a)) := by
  let w := r+s
  have b := cap (t-w) w (add_nonneg hr hs)
  rw [sub_add_cancel] at b
  have cut (y : ℝ) (hy : y ∉ Icc (t-w) t) : mixed ramp r s (t-y) = 0 := by
    apply tent_zero hr hs
    intro h
    exact hy ⟨by dsimp [w]; linarith [h.2], by linarith [h.1]⟩
  rw [reward, ← setIntegral_eq_integral_of_forall_compl_eq_zero cut]
  exact (norm_setIntegral_le_of_norm_le_const (f := fun y => mixed ramp r s (t-y)) (C := r) ((measure_mono Icc_subset_Iic_self).trans_lt (hM.finite t))
    fun y _ => tent_bound hr hs (t-y)).trans (mul_le_mul_of_nonneg_left b hr)

noncomputable def meanMixed (R : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  f t - 2*reward R f t + reward R (reward R f) t

private theorem mixed_joint {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    Continuous (fun z : ℝ × ℝ => mixed f z.1 z.2 t) := by unfold mixed; fun_prop

theorem mixed_integral {R : Measure ℝ} [IsProbabilityMeasure R] (hR : HalfLine R) {f : ℝ → ℝ}
    (hf : Causal f) (t : ℝ) :
    Integrable (fun z : ℝ × ℝ => mixed f z.1 z.2 t) (R.prod R) ∧
    (∫ z : ℝ × ℝ, mixed f z.1 z.2 t ∂R.prod R) = meanMixed R f t := by
  let g := fun x : ℝ => f (t-x)
  have i : Integrable g R := hR.integrable hf t
  have ig : Integrable g (R ∗ R) := (hR.conv hR).integrable hf t
  have mg : Measurable g := (hf.continuous.comp (continuous_const.sub continuous_id)).measurable
  have mc : Measurable (fun z : ℝ × ℝ => z.1+z.2) := measurable_add
  have ij := (integrable_map_measure mg.aestronglyMeasurable mc.aemeasurable).mp ig
  have v (z : ℝ × ℝ) : mixed f z.1 z.2 t = (f t-g z.1)-(g z.2-(g ∘ fun p : ℝ × ℝ => p.1+p.2) z) := rfl
  simp only [v]
  refine ⟨((integrable_const _).sub (i.comp_fst R)).sub ((i.comp_snd R).sub ij), ?_⟩
  have i1 : Integrable (fun z : ℝ × ℝ => f t-g z.1) (R.prod R) := (integrable_const _).sub (i.comp_fst R)
  have i2 : Integrable (fun z : ℝ × ℝ => g z.2-(g ∘ fun p : ℝ × ℝ => p.1+p.2) z) (R.prod R) := (i.comp_snd R).sub ij
  rw [integral_sub i1 i2,
    integral_sub (integrable_const _) (i.comp_fst R), integral_sub (i.comp_snd R) ij,
    integral_const, integral_fun_fst, integral_fun_snd, Function.comp_def, ← integral_map mc.aemeasurable mg.aestronglyMeasurable]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  change (f t-reward R f t)-(reward R f t-reward (R ∗ R) f t) = _
  rw [hR.reward_conv hR hf, meanMixed]
  ring

theorem indexed_mean_mixed (μ R : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure R]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ)
    (hr : ∀ᵐ x ∂R, 0 ≤ x) (ir : Integrable (fun x : ℝ => x) R) (ir₂ : Integrable (fun x : ℝ => x^2) R) :
    Tendsto (fun t => meanMixed R (reward (visits μ ∗ visits μ) ramp) t/t -
        (∫ x, x ∂μ)⁻¹ * meanMixed R (reward (visits μ) ramp) t) atTop (𝓝 0) := by
  let U := visits μ
  let D := U ∗ U
  let j := reward D ramp
  let q := reward U ramp
  let c := (∫ x, x ∂μ)⁻¹
  have cp : 0 < c := inv_pos.mpr hm
  have u : HalfLine U := visits_halfLine μ hp
  have d : HalfLine D := u.conv u
  have hR : HalfLine R := ⟨hr, fun _ => measure_lt_top ..⟩
  have dcont : Causal j := d.causal_reward causal_ramp
  have qcont : Causal q := u.causal_reward causal_ramp
  have both : ∀ᵐ z ∂R.prod R, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hr).and (Measure.quasiMeasurePreserving_snd.ae hr)
  obtain ⟨a,C,ha,hC,cap⟩ := uniform_window_bound μ hp hi hm
  let w := fun z : ℝ × ℝ => z.1*(C*(z.1+z.2+a))
  have wi : Integrable w (R.prod R) := by
    have i := (((ir₂.comp_fst R).add (ir.mul_prod ir)).add ((ir.comp_fst R).mul_const a)).const_mul C
    apply i.congr (.of_forall fun z => ?_)
    change C*(z.1^2+z.1*z.2+z.1*a) = z.1*(C*(z.1+z.2+a))
    ring
  have window {z : ℝ × ℝ} (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) (t : ℝ) :
      |reward U (mixed ramp z.1 z.2) t| ≤ w z := tent_window u cap hz.1 hz.2 t
  obtain ⟨K,kp,H⟩ := visits_horizon_bound μ hp hi hm
  have mass (t : ℝ) (ht : 1 ≤ t) : U.real (Iic t) ≤ (2*K)*t := by
    have b := H t
    rw [horizonScale,max_eq_left (by linarith : 0 ≤ t)] at b
    have ub : U.real (Iic t) ≤ U.real (Iic (t+1)) :=
      ENNReal.toReal_mono (u.finite _).ne (measure_mono (Iic_subset_Iic.mpr (by linarith)))
    nlinarith [mul_nonneg kp.le (sub_nonneg.mpr ht)]
  let F := fun (t : ℝ) (z : ℝ × ℝ) => mixed j z.1 z.2 t/t - c*mixed q z.1 z.2 t
  have bd (t : ℝ) (ht : 1 ≤ t) (z : ℝ × ℝ) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
      ‖F t z‖ ≤ (2*K+c)*w z := by
    let g := mixed ramp z.1 z.2
    have cg : Causal g := mixed_causal causal_ramp hz.1 hz.2
    have cut (s : ℝ) (hs : s ∉ Iic t) : reward U g (t-s) = 0 :=
      (u.causal_reward cg).before _ (sub_neg.mpr (lt_of_not_ge hs))
    have wpos : 0 ≤ w z := (abs_nonneg _).trans (window hz 0)
    have b : |reward D g t| ≤ w z*U.real (Iic t) := by
      rw [u.reward_conv u cg, reward, ← setIntegral_eq_integral_of_forall_compl_eq_zero cut]
      exact norm_setIntegral_le_of_norm_le_const (f := fun s => reward U g (t-s)) (u.finite t)
        (fun s _ => window hz (t-s))
    have tp : 0 < t := by linarith
    change |mixed j z.1 z.2 t/t-c*mixed q z.1 z.2 t| ≤ _
    rw [← mixed_reward d causal_ramp hz.1 hz.2, ← mixed_reward u causal_ramp hz.1 hz.2]
    apply (abs_sub ..).trans
    rw [abs_div,abs_of_pos tp,abs_mul,abs_of_pos cp]
    have bj : |reward D g t| /t ≤ w z*(2*K) := (div_le_iff₀ tp).mpr
      (b.trans ((mul_le_mul_of_nonneg_left (mass t ht) wpos).trans_eq (mul_assoc ..).symm))
    exact (add_le_add bj (mul_le_mul_of_nonneg_left (window hz t) cp.le)).trans_eq (by ring)
  have limit := tendsto_integral_filter_of_dominated_convergence (μ := R.prod R)
    (l := atTop (α := ℝ)) (F := F) (f := fun _ => (0:ℝ)) (fun z => (2*K+c)*w z)
    (.of_forall fun t => (((mixed_joint dcont.continuous t).div_const t).sub
      (continuous_const.mul (mixed_joint qcont.continuous t))).aestronglyMeasurable)
    ((eventually_ge_atTop (1:ℝ)).mono fun t ht => both.mono (fun z hz => bd t ht z hz))
    (wi.const_mul _) (both.mono fun z hz => by
      let g := mixed ramp z.1 z.2
      have cg : Causal g := mixed_causal causal_ramp hz.1 hz.2
      have ck : HasCompactSupport g := HasCompactSupport.intro (K := Icc 0 (z.1+z.2))
        isCompact_Icc (fun _ => tent_zero hz.1 hz.2)
      exact (indexed_renewal_test μ hp hi hm cg.continuous ck cg.before).congr
        fun t => by simp only [F,j,q,g,D,U,c,mixed_reward d causal_ramp hz.1 hz.2,mixed_reward u causal_ramp hz.1 hz.2])
  rw [integral_zero] at limit
  apply limit.congr fun t => ?_
  obtain ⟨ij,ej⟩ := mixed_integral hR dcont t
  obtain ⟨iq,eq⟩ := mixed_integral hR qcont t
  dsimp only [F]
  rw [integral_sub (ij.div_const _) (iq.const_mul _), integral_div, integral_const_mul, ej,eq]

end LeanQueueingTheory.ContinuousTime.Renewal
