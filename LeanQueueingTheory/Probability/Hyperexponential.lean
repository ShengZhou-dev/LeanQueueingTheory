import LeanQueueingTheory.Probability.ExponentialMoments

/-! # Finite hyperexponential mixtures (course definition 2.5)

A mixture of measures, not an arithmetic weighted sum of lifetimes. Component
independence is not needed for a mixture; positive rates and normalized weights
are explicit. Zero mixture weights are allowed.
-/
namespace LeanQueueingTheory.Probability.Hyperexponential
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

structure Parameters (ι : Type*) [Fintype ι] where
  weight : ι → ℝ≥0
  normalized : ∑ i, weight i = 1
  rate : ι → ℝ
  rate_pos : ∀ i, 0 < rate i

variable {ι : Type*} [Fintype ι]

noncomputable def law (p : Parameters ι) : Measure ℝ :=
  ∑ i, (p.weight i : ℝ≥0∞) • expMeasure (p.rate i)

instance (p : Parameters ι) : IsProbabilityMeasure (law p) where
  measure_univ := by
    have hprob (i : ι) : IsProbabilityMeasure (expMeasure (p.rate i)) :=
      isProbabilityMeasure_expMeasure (p.rate_pos i)
    simp [law, Measure.finsetSum_apply, ← ENNReal.ofNNReal_finsetSum, p.normalized]

/-- Equal-rate components reduce the mixture to one exponential law. -/
theorem law_eq_exponential_of_common_rate (p : Parameters ι) {r : ℝ}
    (hr : ∀ i, p.rate i = r) : law p = expMeasure r := by
  simp only [law, hr, ← Finset.sum_smul, ← ENNReal.ofNNReal_finsetSum, p.normalized,
    ENNReal.coe_one, one_smul]

theorem integrable_power (p : Parameters ι) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (law p) := by
  rw [law, integrable_finsetSum_measure]
  intro i _
  exact (Exponential.integrable_power (p.rate_pos i) n).smul_measure (by simp)

theorem moment (p : Parameters ι) (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂law p = ∑ i, (p.weight i : ℝ) * ((n.factorial : ℝ) / p.rate i ^ n) := by
  rw [law, integral_finsetSum_measure]
  · simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
    congr 1
    ext i
    rw [Exponential.moment (p.rate_pos i)]
  · intro i _
    exact (Exponential.integrable_power (p.rate_pos i) n).smul_measure (by simp)

theorem mean (p : Parameters ι) :
    ∫ x : ℝ, x ∂law p = ∑ i, (p.weight i : ℝ) / p.rate i := by
  simpa [div_eq_mul_inv] using moment p 1

theorem variance_eq (p : Parameters ι) :
    variance (fun x : ℝ => x) (law p) =
      2 * (∑ i, (p.weight i : ℝ) / p.rate i ^ 2) -
      (∑ i, (p.weight i : ℝ) / p.rate i)^2 := by
  have hm : MemLp (fun x : ℝ => x) 2 (law p) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (integrable_power p 2)
  rw [variance_eq_sub hm]
  change (∫ x : ℝ, x ^ 2 ∂law p) - (∫ x : ℝ, x ∂law p)^2 = _
  rw [moment, mean]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  norm_num
  ring

theorem survival (p : Parameters ι) {t : ℝ} (ht : 0 ≤ t) :
    (law p).real (Set.Ioi t) = ∑ i, (p.weight i : ℝ) * Real.exp (-(p.rate i * t)) := by
  have hprob (i : ι) : IsProbabilityMeasure (expMeasure (p.rate i)) :=
    isProbabilityMeasure_expMeasure (p.rate_pos i)
  rw [law, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact congrArg ((p.weight i : ℝ) * ·) (Exponential.survival (p.rate_pos i) ht)
  · intro i _
    let := hprob i
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)

/-- The CDF of the mixture, including the negative half-line. -/
theorem cdf_eq (p : Parameters ι) (t : ℝ) :
    cdf (law p) t =
      ∑ i, (p.weight i : ℝ) * (if 0 ≤ t then 1 - Real.exp (-(p.rate i * t)) else 0) := by
  have hprob (i : ι) : IsProbabilityMeasure (expMeasure (p.rate i)) :=
    isProbabilityMeasure_expMeasure (p.rate_pos i)
  rw [cdf_eq_real, law, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    change _ * (expMeasure (p.rate i)).real (Set.Iic t) = _
    rw [← cdf_eq_real, cdf_expMeasure_eq (p.rate_pos i)]
  · intro i _
    let := hprob i
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)

/-- Mixtures of exponential lifetimes have squared coefficient of variation at least one. -/
theorem mean_sq_le_variance (p : Parameters ι) :
    (∫ x : ℝ, x ∂law p)^2 ≤ variance (fun x : ℝ => x) (law p) := by
  rw [mean, variance_eq]
  let m : ℝ := ∑ i, (p.weight i : ℝ) / p.rate i
  have hn : ∑ i, (p.weight i : ℝ) = 1 := by exact_mod_cast p.normalized
  have hp : 0 ≤ ∑ i, (p.weight i : ℝ) * (1 / p.rate i - m)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (p.weight i).coe_nonneg (sq_nonneg _))
  have he : (∑ i, (p.weight i : ℝ) * (1 / p.rate i - m)^2) =
      (∑ i, (p.weight i : ℝ) / p.rate i ^ 2) - m^2 := by
    calc
      _ = (∑ i, (p.weight i : ℝ) / p.rate i ^ 2) -
          2 * m * (∑ i, (p.weight i : ℝ) / p.rate i) +
          m^2 * (∑ i, (p.weight i : ℝ)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hn]; change _ - 2 * m * m + m^2 * 1 = _; ring
  rw [he] at hp
  change m^2 ≤ 2 * (∑ i, (p.weight i : ℝ) / p.rate i ^ 2) - m^2
  linarith

end LeanQueueingTheory.Probability.Hyperexponential
