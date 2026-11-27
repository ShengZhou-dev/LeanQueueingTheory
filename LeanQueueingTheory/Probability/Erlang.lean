import LeanQueueingTheory.Probability.ExponentialMoments
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Serial exponential stages (course definition 2.4)

The distribution is constructed as the sum of coordinates under a finite product
of exponential measures. Thus independence is supplied by an actual probability
space. The generic heterogeneous-rate case is also called hypoexponential.
The textbook Erlang convention uses `stages * rate` as each stage's rate, so the
whole lifetime has mean `1 / rate`. The density and CDF are in `Probability.ErlangDensity`.
-/
namespace LeanQueueingTheory.Probability.Erlang
open MeasureTheory ProbabilityTheory
open scoped BigOperators

structure Parameters (ι : Type*) [Fintype ι] where
  rate : ι → ℝ
  rate_pos : ∀ i, 0 < rate i

variable {ι : Type*} [Fintype ι]

instance (p : Parameters ι) (i : ι) : IsProbabilityMeasure (expMeasure (p.rate i)) :=
  isProbabilityMeasure_expMeasure (p.rate_pos i)

noncomputable def stageSpace (p : Parameters ι) : Measure (ι → ℝ) :=
  Measure.pi (fun i => expMeasure (p.rate i))

instance (p : Parameters ι) : IsProbabilityMeasure (stageSpace p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => expMeasure (p.rate i))))

noncomputable def law (p : Parameters ι) : Measure ℝ :=
  (stageSpace p).map (fun x => ∑ i, x i)

instance (p : Parameters ι) : IsProbabilityMeasure (law p) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem coordinate_memLp (p : Parameters ι) (i : ι) :
    MemLp (fun x : ι → ℝ => x i) 2 (stageSpace p) := by
  have h : MemLp (fun x : ℝ => x) 2 (expMeasure (p.rate i)) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (Exponential.integrable_power (p.rate_pos i) 2)
  exact h.comp_measurePreserving (measurePreserving_eval (fun i => expMeasure (p.rate i)) i)

theorem mean (p : Parameters ι) : ∫ x : ℝ, x ∂law p = ∑ i, 1 / p.rate i := by
  rw [law, integral_map (by fun_prop) (by fun_prop),
    integral_finsetSum _ (fun i _ => (coordinate_memLp p i).integrable (by norm_num))]
  apply Finset.sum_congr rfl
  intro i _
  have h := (measurePreserving_eval (fun i => expMeasure (p.rate i)) i).hasLaw.integral_eq
  exact h.trans (Exponential.mean (p.rate_pos i))

theorem variance_eq (p : Parameters ι) :
    variance (fun x : ℝ => x) (law p) = ∑ i, 1 / p.rate i ^ 2 := by
  rw [law, variance_map (by fun_prop) (by fun_prop)]
  change variance (fun x : ι → ℝ => ∑ i, x i) (stageSpace p) = _
  have hm (i : ι) : MemLp (fun x : ℝ => x) 2 (expMeasure (p.rate i)) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (Exponential.integrable_power (p.rate_pos i) 2)
  have hv := variance_sum_pi hm
  rw [show (∑ i, fun x : ι → ℝ => x i) = (fun x => ∑ i, x i) by ext x; simp] at hv
  rw [stageSpace, hv]
  apply Finset.sum_congr rfl
  intro i _
  exact Exponential.variance_eq (p.rate_pos i)

/-- Any independent collection with these component laws has the constructed sum law. -/
theorem hasLaw_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : Parameters ι) (X : ι → Ω → ℝ) (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure (p.rate i)) P) :
    HasLaw (fun ω => ∑ i, X i ω) (law p) P := by
  have hjoint := hind.hasLaw_pi hlaw
  have hsum : HasLaw (fun x : ι → ℝ => ∑ i, x i) (law p) (stageSpace p) :=
    ⟨by fun_prop, rfl⟩
  exact hsum.fun_comp hjoint

/-- Course convention: the overall mean stays fixed when the number of stages changes. -/
def homogeneous (stages : ℕ) (rate : ℝ) (hn : 0 < stages) (hr : 0 < rate) :
    Parameters (Fin stages) where
  rate _ := stages * rate
  rate_pos _ := mul_pos (Nat.cast_pos.mpr hn) hr

theorem homogeneous_mean (stages : ℕ) (rate : ℝ) (hn : 0 < stages) (hr : 0 < rate) :
    ∫ x : ℝ, x ∂law (homogeneous stages rate hn hr) = 1 / rate := by
  rw [mean]
  simp only [homogeneous, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : (stages : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have ht : rate ≠ 0 := hr.ne'
  field_simp

theorem homogeneous_variance (stages : ℕ) (rate : ℝ) (hn : 0 < stages) (hr : 0 < rate) :
    variance (fun x : ℝ => x) (law (homogeneous stages rate hn hr)) =
      1 / ((stages : ℝ) * rate ^ 2) := by
  rw [variance_eq]
  simp only [homogeneous, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : (stages : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have ht : rate ≠ 0 := hr.ne'
  field_simp

/-- Finite second moment of the actual sum distribution. -/
theorem memLp_two (p : Parameters ι) : MemLp (fun x : ℝ => x) 2 (law p) := by
  rw [law, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact memLp_finsetSum _ (fun i _ => coordinate_memLp p i)

/-- A quantitative deterministic-limit bound for the textbook fixed-mean convention. -/
theorem homogeneous_deviation_le (stages : ℕ) (rate : ℝ)
    (hn : 0 < stages) (hr : 0 < rate) {ε : ℝ} (he : 0 < ε) :
    (law (homogeneous stages rate hn hr)).real {x | ε ≤ |x - 1 / rate|} ≤
      1 / ((stages : ℝ) * rate ^ 2 * ε ^ 2) := by
  have h := meas_ge_le_variance_div_sq (memLp_two (homogeneous stages rate hn hr)) he
  rw [homogeneous_mean, homogeneous_variance] at h
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  convert! hh using 1
  ring

/-- Erlang lifetimes with fixed mean concentrate at that mean as stages increase. -/
theorem homogeneous_concentrates (rate : ℝ) (hr : 0 < rate) {ε : ℝ} (he : 0 < ε) :
    Filter.Tendsto (fun n : ℕ =>
      (law (homogeneous (n + 1) rate (Nat.succ_pos n) hr)).real {x | ε ≤ |x - 1 / rate|})
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun n : ℕ => 1 / (((n : ℝ) + 1) * rate ^ 2 * ε ^ 2))
      Filter.atTop (nhds 0) := by
    convert! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const
      (rate ^ 2 * ε ^ 2) using 1
    · ext n
      field_simp
    · simp
  refine squeeze_zero (fun n => measureReal_nonneg)
    (fun n => ?_) hlim
  simpa only [Nat.cast_add, Nat.cast_one] using
    homogeneous_deviation_le (n + 1) rate (Nat.succ_pos n) hr he

end LeanQueueingTheory.Probability.Erlang
