import LeanQueueingTheory.Queue.EmbeddedMG1
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Randomization and arrivals during a random service time
A Markov kernel gives the full conditional count law at every service time.
Its composition with the service distribution gives the unconditional count.
-/
namespace LeanQueueingTheory.Probability.Randomization
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Θ E : Type*} [MeasurableSpace Θ] [MeasurableSpace E]

theorem event (μ : Measure Θ) (K : Kernel Θ E) {s : Set E} (hs : MeasurableSet s) :
    (K ∘ₘ μ) s = ∫⁻ θ, K θ s ∂μ := Measure.bind_apply hs K.aemeasurable

theorem cdf (μ : Measure Θ) (K : Kernel Θ ℝ) (t : ℝ) :
    (K ∘ₘ μ) (Iic t) = ∫⁻ θ, K θ (Iic t) ∂μ := event μ K measurableSet_Iic

theorem expectation (μ : Measure Θ) [IsProbabilityMeasure μ] (K : Kernel Θ E) [IsMarkovKernel K]
    {f : E → ℝ} (h : Integrable f (K ∘ₘ μ)) :
    ∫ x, f x ∂(K ∘ₘ μ) = ∫ θ, ∫ x, f x ∂K θ ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at h ⊢
  exact Kernel.integral_comp h

noncomputable def arrivals (r : ℝ≥0) : Kernel ℝ≥0 ℕ where
  toFun s := poissonMeasure (r*s)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simp only [poissonMeasure,Measure.sum_apply _ hD, Measure.smul_apply, smul_eq_mul]
    fun_prop

instance (r : ℝ≥0) : IsMarkovKernel (arrivals r) := ⟨fun _ => by dsimp [arrivals]; infer_instance⟩

theorem poisson_pgf (r : ℝ≥0) (z : ℝ) : (∫ n : ℕ, z^n ∂poissonMeasure r) = Real.exp (r*(z-1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, Real.exp (-r) * (((r : ℝ)*z)^n / n.factorial) := by
      congr with n
      rw [smul_eq_mul, mul_pow]
      ring
    _ = _ := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ)*z)).tsum_eq,
        ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring

theorem mixed_mass (μ : Measure ℝ≥0) (r : ℝ≥0) (k : ℕ) :
    (arrivals r ∘ₘ μ) {k} =
    ∫⁻ s, ENNReal.ofReal (Real.exp (-(r*s : ℝ≥0)) * ((r*s : ℝ≥0) : ℝ)^k/k.factorial) ∂μ := by
  rw [event μ _ (measurableSet_singleton _)]
  simp only [arrivals,Kernel.coe_mk,poissonMeasure_singleton]

theorem service_pgf (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (r : ℝ≥0) {z : ℝ} (hz : z ∈ Icc 0 1) :
    (∫ n : ℕ, z^n ∂(arrivals r ∘ₘ μ)) = ∫ s, Real.exp (-(r : ℝ)*(1-z)*s) ∂μ := by
  have hi : Integrable (fun n : ℕ => z^n) (arrivals r ∘ₘ μ) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 _)]
      exact pow_le_one₀ hz.1 hz.2)
  rw [expectation μ (arrivals r) hi]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  change (∫ n : ℕ, z^n ∂poissonMeasure (r*s)) = Real.exp _
  rw [poisson_pgf]
  simp only [NNReal.coe_mul]
  congr 1
  ring

theorem integrable_service_count (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (r : ℝ≥0)
    (hm : Integrable (fun s : ℝ≥0 => (s : ℝ)) μ) :
    Integrable (fun n : ℕ => (n : ℝ)) (arrivals r ∘ₘ μ) := by
  apply (Measure.integrable_comp_iff Measurable.of_discrete.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun s => Poisson.integrable_count (r*s), ?_⟩
  have hmean (s : ℝ≥0) : (∫ n : ℕ, ‖(n : ℝ)‖ ∂arrivals r s) = (r : ℝ)*s := by
    simp only [Real.norm_natCast, arrivals,Kernel.coe_mk,Poisson.mean,NNReal.coe_mul]
  simp_rw [hmean]
  exact hm.const_mul _

theorem service_count_mean (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (r : ℝ≥0)
    (hm : Integrable (fun s : ℝ≥0 => (s : ℝ)) μ) :
    (∫ n : ℕ, (n : ℝ) ∂(arrivals r ∘ₘ μ)) = r * ∫ s : ℝ≥0, (s : ℝ) ∂μ := by
  rw [expectation _ _ (integrable_service_count μ r hm)]
  simp only [arrivals,Kernel.coe_mk,Poisson.mean,NNReal.coe_mul,integral_const_mul]

open Queue.EmbeddedMG1

/-- The Pollaczek–Khinchine transform under the stationary embedded recursion.
Finite mean service suffices, including when the stationary population has
infinite mean. The PGF at one is given separately by normalization. -/
theorem pk_service_transform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q A : Ω → ℕ} (h : Equilibrium Q A P) (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (r : ℝ≥0)
    (hA : HasLaw A (arrivals r ∘ₘ μ) P) (hm : Integrable (fun s : ℝ≥0 => (s : ℝ)) μ)
    (hs : (r : ℝ)*(∫ s : ℝ≥0, (s : ℝ) ∂μ) < 1) {z : ℝ} (hz : z ∈ Ico 0 1) :
    let ρ := (r : ℝ)*∫ s : ℝ≥0, (s : ℝ) ∂μ
    let V := ∫ s : ℝ≥0, Real.exp (-(r : ℝ)*(1-z)*s) ∂μ
    pgf Q P z = (1-z)*(1-ρ)*V/(V-z) := by
  dsimp only
  have ha : Integrable (fun ω => (A ω : ℝ)) P :=
    (hA.measurePreserving h.a_meas).integrable_comp_of_integrable (integrable_service_count μ r hm)
  have hmean : (∫ ω, (A ω : ℝ) ∂P) = (r : ℝ)*∫ s : ℝ≥0, (s : ℝ) ∂μ :=
    (hA.integral_comp (f := fun n : ℕ => (n : ℝ)) Measurable.of_discrete.aestronglyMeasurable).trans
      (service_count_mean μ r hm)
  have hv := (hA.integral_comp (f := fun n : ℕ => z^n) Measurable.of_discrete.aestronglyMeasurable).trans
    (service_pgf μ r ⟨hz.1,hz.2.le⟩)
  change pgf A P z = _ at hv
  have lower (n : ℕ) : 1 - (1-z)*n ≤ z^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := mul_le_mul_of_nonneg_right ih hz.1
      rw [pow_succ,Nat.cast_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1-z))]
  have hi_z : Integrable (fun ω => z^A ω) P := by
    apply Integrable.of_bound ((Measurable.of_discrete (f := fun n : ℕ => z^n)).comp h.a_meas).aestronglyMeasurable 1
    exact ae_of_all _ fun ω => by
      change ‖z^A ω‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 _)]
      exact pow_le_one₀ hz.1 hz.2.le
  have hi_lb : Integrable (fun ω => (1:ℝ) - (1-z)*(A ω : ℝ)) P := (integrable_const _).sub (ha.const_mul _)
  have hh := integral_mono hi_lb hi_z (fun ω => lower (A ω))
  rw [integral_sub (integrable_const 1) (ha.const_mul _),integral_const_mul,hmean] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  have hg : z < pgf A P z := lt_of_lt_of_le (by nlinarith [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hs)]) hh
  rw [←hv,←hmean]
  exact pk_pgf_of_finite_arrivals h ⟨hz.1,hz.2.le⟩ ha hg.ne'

theorem pgf_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Ω → ℕ) :
    pgf Q P 1 = 1 := by simp [pgf]

end LeanQueueingTheory.Probability.Randomization
