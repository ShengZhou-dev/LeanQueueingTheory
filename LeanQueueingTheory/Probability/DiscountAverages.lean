import LeanQueueingTheory.Probability.DiscountMoments

/-! # Discounted moments of nonnegative laws -/
namespace LeanQueueingTheory.Probability.Discount
open MeasureTheory Set Filter Real
open scoped NNReal Topology
variable (D : Measure ℝ≥0) [IsProbabilityMeasure D]

noncomputable def lst (q : ℝ) := ∫ x : ℝ≥0,exp (-q*x) ∂D
noncomputable abbrev momentAverage (k : ℕ) (q : ℝ) := average D id k q

theorem exp_bound {q : ℝ} (hq : 0≤q) (x : ℝ≥0) : ‖exp (-q*x)‖≤1 := by
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) x.coe_nonneg)

theorem lst_range {q : ℝ} (hq : 0≤q) : lst D q∈Icc 0 1 := by
  refine ⟨integral_nonneg fun _ => (exp_pos _).le,(le_abs_self _).trans ?_⟩
  simpa [lst,Real.norm_eq_abs] using (norm_integral_le_of_norm_le_const (ae_of_all D (exp_bound hq)))

theorem lst_limit {a : ℕ → ℝ} (pos : ∀ n,0≤a n) (zero : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => lst D (a n)) atTop (𝓝 1) := by
  have lim (x : ℝ≥0) : Tendsto (fun n => exp (-(a n)*x)) atTop (𝓝 1) := by simpa [←Real.exp_eq_exp_ℝ] using ((zero.neg.mul_const (x:ℝ)).exp)
  simpa [lst] using (tendsto_integral_of_dominated_convergence (μ := D) (fun _ => (1:ℝ))
    (F := fun n (x : ℝ≥0) => exp (-(a n)*x)) (fun _ => by fun_prop) (integrable_const _)
    (fun n => ae_of_all _ (exp_bound (pos n))) (ae_of_all _ lim))

theorem remainder_meas (k : ℕ) (q : ℝ) : Measurable (fun x : ℝ≥0 => remainder k q x) :=
  (continuous_remainder k).measurable.comp (measurable_const.prodMk NNReal.continuous_coe.measurable)

theorem first_integrable {q : ℝ} (hq : 0<q) : Integrable (fun x : ℝ≥0 => remainder 0 q x) D := by
  apply Integrable.of_bound (remainder_meas ..).aestronglyMeasurable (1/q)
  apply ae_of_all; intro x; rw [Real.norm_eq_abs,abs_of_nonneg (bounds 0 hq.le x.coe_nonneg).1,le_div_iff₀ hq,mul_comm,first_identity]
  linarith [exp_pos (-q*(x:ℝ))]

theorem first_average {q : ℝ} (hq : 0<q) : q*momentAverage D 0 q=1-lst D q := by
  rw [momentAverage,average,←integral_const_mul]
  simp only [id_eq,first_identity]
  rw [integral_sub (integrable_const _) (Integrable.of_bound (by fun_prop) 1 (ae_of_all D (exp_bound hq.le)))]
  simp [lst]

omit [IsProbabilityMeasure D] in
theorem second_integrable (hi : Integrable (fun x : ℝ≥0 => (x:ℝ)) D) {q : ℝ} (hq : 0<q) :
    Integrable (fun x : ℝ≥0 => remainder 1 q x) D := by
  apply (hi.div_const q).mono' (remainder_meas ..).aestronglyMeasurable
  apply ae_of_all; intro x; rw [Real.norm_eq_abs,abs_of_nonneg (bounds 1 hq.le x.coe_nonneg).1]
  change remainder 1 q x≤(x:ℝ)/q
  rw [le_div_iff₀ hq,mul_comm,second_identity]; linarith [(bounds 0 hq.le x.coe_nonneg).1]

theorem second_average (hi : Integrable (fun x : ℝ≥0 => (x:ℝ)) D) {q : ℝ} (hq : 0<q) :
    q*momentAverage D 1 q=(∫ x : ℝ≥0,(x:ℝ) ∂D)-momentAverage D 0 q := by
  rw [momentAverage,average,←integral_const_mul]; simp only [id_eq,second_identity]
  exact integral_sub hi (first_integrable D hq)

end LeanQueueingTheory.Probability.Discount
