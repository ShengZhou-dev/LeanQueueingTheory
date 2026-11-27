import LeanQueueingTheory.Markov.BatchMarkov

/-! # The matrix probability generating function of the actual BMAP count -/
namespace LeanQueueingTheory.Markov.BatchMarkov
open MeasureTheory ProbabilityTheory Matrix NormedSpace Set PhaseType
open scoped NNReal ENNReal Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I] (B : BatchMarkov I)

noncomputable def gain (z : ℝ≥0) (i j : I) := ∑' b : ℕ, (z:ℝ≥0∞)^b * B.mark i (j,b)
noncomputable def stepMatrix (z : ℝ≥0) : Matrix I I ℝ := fun i j => (B.gain z i j).toReal

theorem gain_le_one (z : ℝ≥0) (hz : z≤1) (i j : I) : B.gain z i j ≤ 1 := by
  have h := (B.mark i).tsum_coe
  rw [ENNReal.tsum_prod',tsum_fintype] at h
  calc
    _ ≤ ∑' b, B.mark i (j,b) := ENNReal.tsum_le_tsum fun b => mul_le_of_le_one_left' (pow_le_one' (by exact_mod_cast hz) b)
    _ ≤ ∑ k, ∑' b, B.mark i (k,b) := Finset.single_le_sum (f := fun k => ∑' b, B.mark i (k,b)) (fun _ _ => zero_le) (Finset.mem_univ j)
    _ = _ := h

theorem gain_real (z : ℝ≥0) (hz : z≤1) (i j : I) :
    ENNReal.ofReal (B.stepMatrix z i j) = B.gain z i j :=
  ENNReal.ofReal_toReal (lt_of_le_of_lt (B.gain_le_one z hz i j) ENNReal.one_lt_top).ne

theorem step_series (z : ℝ≥0) (i j : I) :
    B.stepMatrix z i j = ∑' b, (z:ℝ)^b * B.weight i j b := by
  rw [stepMatrix,gain,ENNReal.tsum_toReal_eq]
  · apply tsum_congr; intro b
    change (((z:ℝ≥0∞)^b * ENNReal.ofReal (B.weight i j b))).toReal = _
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,ENNReal.toReal_ofReal (B.weight_nonneg ..)]
  · intro b; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ((B.mark i).apply_ne_top _)

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem transform_step (z : ℝ≥0) (x : State I) (v : I → ℝ≥0∞) :
    (∫⁻ y, (z:ℝ≥0∞)^y.1 * v y.2 ∂B.kernel x) = (z:ℝ≥0∞)^x.1 * ∑ j, B.gain z x.2 j * v j := by
  change (∫⁻ y, _ ∂((B.mark x.2).map (advance x)).toMeasure) = _
  rw [←PMF.toMeasure_map _ _ Measurable.of_discrete,lintegral_map Measurable.of_discrete Measurable.of_discrete,
    lintegral_countable',ENNReal.tsum_prod',tsum_fintype]
  simp only [advance,pow_add,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),gain,
    ←ENNReal.tsum_mul_right,Finset.mul_sum,←ENNReal.tsum_mul_left]
  apply Finset.sum_congr rfl; intro i _
  apply tsum_congr; intro b; ac_rfl

theorem transform_power (z : ℝ≥0) (hz : z≤1) (n : ℕ) (x : State I) (j : I) :
    (∫⁻ y, (z:ℝ≥0∞)^y.1 * (if y.2=j then 1 else 0) ∂(B.kernel^n) x) =
      (z:ℝ≥0∞)^x.1 * ENNReal.ofReal ((B.stepMatrix z ^ n) x.2 j) := by
  induction n generalizing x with
  | zero =>
    change (∫⁻ y, _ ∂Measure.dirac x)=_
    by_cases e : x.2=j <;> simp [e]
  | succ n ih =>
    rw [pow_succ,pow_succ']
    change (∫⁻ y, _ ∂((B.kernel^n) ∘ₖ B.kernel) x) = _
    rw [Kernel.lintegral_comp _ _ _ Measurable.of_discrete]
    simp_rw [ih]
    rw [B.transform_step z x (fun k => ENNReal.ofReal ((B.stepMatrix z ^ n) k j)),Matrix.mul_apply,ENNReal.ofReal_sum_of_nonneg]
    · congr 1; apply Finset.sum_congr rfl; intro k _
      rw [ENNReal.ofReal_mul (show 0 ≤ B.stepMatrix z x.2 k from ENNReal.toReal_nonneg),B.gain_real z hz]
    · intro k _
      exact mul_nonneg ENNReal.toReal_nonneg (Substochastic.power_nonneg (B.stepMatrix z) (fun _ _ => ENNReal.toReal_nonneg) n k j)

noncomputable def symbol (z : ℝ≥0) : Matrix I I ℝ :=
  fun i j => B.silent i j + ∑' k, (z:ℝ)^(k+1)*B.batch k i j

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem weighted_summable (z : ℝ≥0) (hz : z≤1) (i j : I) :
    Summable (fun k => (z:ℝ)^(k+1)*B.batch k i j) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg z.coe_nonneg _) (B.nonneg k i j))
    (fun k => mul_le_of_le_one_left (B.nonneg k i j) (pow_le_one₀ z.coe_nonneg (by exact_mod_cast hz))) (B.summable i j)

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem symbol_eq (z : ℝ≥0) (hz : z≤1) :
    B.symbol z = (B.speed:ℝ) • (B.stepMatrix z-1) := by
  ext i j
  rw [Matrix.smul_apply,Matrix.sub_apply,B.step_series]
  have hs : Summable (fun k => (z:ℝ)^(k+1)*B.weight i j (k+1)) := by
    simpa only [weight,mul_left_comm] using (B.weighted_summable z hz i j).mul_left (B.speed:ℝ)⁻¹
  rw [show (∑' b, (z:ℝ)^b*B.weight i j b) = (z:ℝ)^0*B.weight i j 0 + ∑' k, (z:ℝ)^(k+1)*B.weight i j (k+1)
    from (Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hs))]
  simp only [weight,killed,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pow_zero,one_mul]
  simp_rw [mul_left_comm ((z:ℝ)^(_+1)) (B.speed:ℝ)⁻¹,tsum_mul_left]
  change B.silent i j+_ = (B.speed:ℝ)*((1:Matrix I I ℝ) i j + (B.speed:ℝ)⁻¹*B.silent i j + _ - _)
  field_simp [NNReal.coe_ne_zero.mpr B.speed_pos.ne']; ring

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
set_option backward.isDefEq.respectTransparency false in
theorem poisson_series (A : Matrix I I ℝ) (c t : ℝ≥0) (i j : I) :
    HasSum (fun n : ℕ => (Probability.Poisson.countLaw c t).real {n} * (A^n) i j)
      (exp ((t:ℝ) • ((c:ℝ) • (A-1))) i j) := by
  let a := (c:ℝ)*t
  have eq : (t:ℝ) • ((c:ℝ) • (A-1)) = (-a) • (1:Matrix I I ℝ)+a • A := by
    simp [a,smul_smul,mul_comm,sub_eq_neg_add]
  have com : Commute ((-a) • (1:Matrix I I ℝ)) (a • A) := ((Commute.one_left A).smul_left _).smul_right _
  have scalar : exp ((-a) • (1:Matrix I I ℝ)) = Real.exp (-a) • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ] using
      (algebraMap_exp_comm (𝔸 := Matrix I I ℝ) (-a)).symm
  rw [eq,Matrix.exp_add_of_commute _ _ com,scalar,smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]
  have e := (Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) (a • A)) i) j).mul_left (Real.exp (-a))
  apply e.congr_fun
  intro n
  simp only [Probability.Poisson.countLaw_singleton,smul_pow,Matrix.smul_apply,smul_eq_mul,a]
  ring

theorem matrix_pgf (z : ℝ≥0) (hz : z≤1) (t : ℝ≥0) (i j : I) :
    (∫⁻ y, (z:ℝ≥0∞)^y.1*(if y.2=j then 1 else 0) ∂Uniformization.transition B.kernel B.speed t (0,i)).toReal
      = exp ((t:ℝ) • B.symbol z) i j := by
  let ν := Probability.Poisson.countLaw B.speed t
  rw [Uniformization.transition,Uniformization.lintegral_mix]
  simp_rw [B.transform_power z hz]
  simp only [pow_zero,one_mul,lintegral_countable']
  rw [ENNReal.tsum_toReal_eq]
  · rw [B.symbol_eq z hz,←(poisson_series (B.stepMatrix z) B.speed t i j).tsum_eq]
    apply tsum_congr; intro n
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Substochastic.power_nonneg (B.stepMatrix z) (fun _ _ => ENNReal.toReal_nonneg) n i j),mul_comm]
    rfl
  · intro n; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end LeanQueueingTheory.Markov.BatchMarkov
