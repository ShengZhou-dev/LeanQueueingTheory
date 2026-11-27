import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Positive Laplace remainders at the boundary of the transform domain

The first two integrated Taylor remainders recover moments even if exponential
moments of positive order do not exist. Fatou's lemma also detects finiteness
of a moment from a finite limit of the discounted integrals.
-/
namespace LeanQueueingTheory.Probability.Discount
open MeasureTheory Filter Set Real
open scoped Topology NNReal ENNReal

noncomputable def remainder (k : ℕ) (q x : ℝ) := ∫ t in 0..x,(x-t)^k*exp (-q*t)

theorem continuous_remainder (k : ℕ) : Continuous (fun p : ℝ × ℝ => remainder k p.1 p.2) := by
  unfold remainder; fun_prop

theorem bounds (k : ℕ) {q x : ℝ} (hq : 0≤q) (hx : 0≤x) :
    0≤remainder k q x ∧ remainder k q x≤remainder k 0 x := by
  constructor
  · apply intervalIntegral.integral_nonneg hx
    intro t ht; exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (exp_pos _).le
  · apply intervalIntegral.integral_mono_on hx ((by fun_prop : Continuous (fun t : ℝ => (x-t)^k*exp (-q*t))).intervalIntegrable ..)
      ((by fun_prop : Continuous (fun t : ℝ => (x-t)^k*exp (-0*t))).intervalIntegrable ..)
    intro t ht
    simpa using (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht.1))
      (pow_nonneg (sub_nonneg.mpr ht.2) k))

theorem first_zero (x : ℝ) : remainder 0 0 x=x := by simp [remainder]
theorem second_zero (x : ℝ) : remainder 1 0 x=x^2/2 := by
  simp only [remainder,pow_one,neg_zero,zero_mul,exp_zero,mul_one]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => x) (g := fun t : ℝ => t) intervalIntegrable_const (continuous_id.intervalIntegrable ..),intervalIntegral.integral_const,integral_id]
  simp; ring

theorem first_identity (q x : ℝ) : q*remainder 0 q x=1-exp (-q*x) := by
  let f (t : ℝ):=exp (-q*t)
  have der (t : ℝ) : HasDerivAt (fun u : ℝ => -f u) (q*f t) t := by
    convert! (((hasDerivAt_id t).const_mul (-q)).exp.neg) using 1; dsimp [f]; ring
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => der t)
    ((by unfold f; fun_prop : Continuous (fun t => q*f t)).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at eq
  simpa [remainder,f,sub_eq_add_neg,add_comm] using eq

theorem second_identity (q x : ℝ) : q*remainder 1 q x=x-remainder 0 q x := by
  let f (t : ℝ):=exp (-q*t)
  let h (t : ℝ):=(x-t)*f t
  have der (t : ℝ) : HasDerivAt (fun u : ℝ => -h u) (f t+q*h t) t := by
    convert! ((((hasDerivAt_id t).const_sub x).mul ((hasDerivAt_id t).const_mul (-q)).exp).neg) using 1
    dsimp [h,f]; ring
  have cf : Continuous f := by unfold f; fun_prop
  have ch : Continuous h := (continuous_const.sub continuous_id).mul cf
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => der t)
    ((cf.add (continuous_const.mul ch)).intervalIntegrable ..)
  rw [intervalIntegral.integral_add (f := f) (g := fun t : ℝ => q*h t) (cf.intervalIntegrable ..) ((continuous_const.mul ch).intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at eq
  simp only [h,f,sub_self,zero_mul,neg_zero,sub_zero,mul_zero,exp_zero,mul_one,sub_neg_eq_add,zero_add] at eq
  simp only [remainder,pow_zero,one_mul,pow_one]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ≥0) (mX : Measurable X)
noncomputable def average (k : ℕ) (q : ℝ) := ∫ w,remainder k q (X w) ∂P

include mX
theorem average_limit {k : ℕ} (hi : Integrable (fun w => remainder k 0 (X w)) P)
    {a : ℕ → ℝ} (pos : ∀ n,0≤a n) (zero : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => average P X k (a n)) atTop (𝓝 (average P X k 0)) := by
  let F (n : ℕ) (w : Ω):=remainder k (a n) (X w)
  have hm (n : ℕ) : Measurable (F n) := (continuous_remainder k).measurable.comp
    (measurable_const.prodMk (NNReal.continuous_coe.measurable.comp mX))
  apply tendsto_integral_of_dominated_convergence (μ := P) (F := F) (fun w => remainder k 0 (X w))
    (fun n => (hm n).aestronglyMeasurable) hi
  · intro n; apply ae_of_all; intro w
    rw [Real.norm_eq_abs,abs_of_nonneg (bounds k (pos n) (X w).coe_nonneg).1]
    exact (bounds k (pos n) (X w).coe_nonneg).2
  · exact ae_of_all _ fun w => (continuous_remainder k).continuousAt.tendsto.comp (zero.prodMk_nhds tendsto_const_nhds)

theorem recover {k : ℕ} {a : ℕ → ℝ} (pos : ∀ n,0≤a n) (zero : Tendsto a atTop (𝓝 0))
    (hi : ∀ n,Integrable (fun w => remainder k (a n) (X w)) P) {c : ℝ}
    (limit : Tendsto (fun n => average P X k (a n)) atTop (𝓝 c)) :
    Integrable (fun w => remainder k 0 (X w)) P ∧ average P X k 0=c := by
  let F (n : ℕ) (w : Ω):=remainder k (a n) (X w)
  have hm : Measurable (fun w => remainder k 0 (X w)) := (continuous_remainder k).measurable.comp (measurable_const.prodMk (NNReal.continuous_coe.measurable.comp mX))
  have fs (n : ℕ) : (∫⁻ w,ENNReal.ofReal (F n w) ∂P)=ENNReal.ofReal (average P X k (a n)) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun w => (bounds k (pos n) (X w).coe_nonneg).1)).symm
  have pt (w : Ω) : Tendsto (fun n => ENNReal.ofReal (F n w)) atTop (𝓝 (ENNReal.ofReal (remainder k 0 (X w)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((continuous_remainder k).continuousAt.tendsto.comp (zero.prodMk_nhds tendsto_const_nhds))
  have fatou:=lintegral_liminf_le' (μ := P) (f := fun n w => ENNReal.ofReal (F n w)) (u := atTop)
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
  have lc : Tendsto (fun n => ENNReal.ofReal (average P X k (a n))) atTop (𝓝 (ENNReal.ofReal c)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp limit
  simp only [fun w => (pt w).liminf_eq,fs,lc.liminf_eq] at fatou
  have int : Integrable (fun w => remainder k 0 (X w)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun w => (bounds k le_rfl (X w).coe_nonneg).1)).mp (fatou.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨int,tendsto_nhds_unique (average_limit P X mX int pos zero) limit⟩

end LeanQueueingTheory.Probability.Discount
