import LeanQueueingTheory.Queue.BatchSize
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # The extra-population law in the vacation decomposition (§6.7)

When a busy period starts with b customers, its possible extra-population
labels are 0 through b-1. Sampling these labels with unit weight
size-biases the initial population. The marginal is the normalized tail
of the busy-start population.
-/
namespace LeanQueueingTheory.Queue.VacationBacklog
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable (B : Measure ℕ)

noncomputable def extra := (BatchSize.individuals B).map Prod.snd

theorem probability (hi : Integrable (fun n : ℕ => (n : ℝ)) B)
    (hm : 0 < ∫ n : ℕ, (n : ℝ) ∂B) : IsProbabilityMeasure (extra B) := by
  let : IsProbabilityMeasure (BatchSize.individuals B) := cond_isProbabilityMeasure_of_finite
    ((BatchSize.total_eq_mean B hi).symm ▸ (ENNReal.ofReal_pos.mpr hm).ne')
    ((BatchSize.total_eq_mean B hi).symm ▸ ENNReal.ofReal_ne_top)
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

theorem extra_mass (hi : Integrable (fun n : ℕ => (n : ℝ)) B)
    (hm : 0 < ∫ n : ℕ, (n : ℝ) ∂B) (k : ℕ) :
    (extra B).real {k} = B.real (Ioi k) / (∫ n : ℕ, (n : ℝ) ∂B) := by
  have he : BatchSize.eligible ∩ Prod.snd ⁻¹' {k} = Ioi k ×ˢ {k} := by
    ext ⟨n,j⟩; simp [BatchSize.eligible]; grind
  rw [extra, measureReal_def, Measure.map_apply measurable_snd (measurableSet_singleton _),
    BatchSize.individuals, cond_apply (show MeasurableSet BatchSize.eligible from .of_discrete), he, Measure.prod_prod,
    Measure.count_singleton, mul_one, BatchSize.total_eq_mean B hi, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le]
  simp [measureReal_def, div_eq_mul_inv, mul_comm]

/-- For any bounded weight, integrate by summing over all available
labels before averaging over the original busy-start distribution. -/
theorem label_integral (hi : Integrable (fun n : ℕ => (n : ℝ)) B)
    (hm : 0 < ∫ n : ℕ, (n : ℝ) ∂B) (f : ℕ → ℝ) (bound : ∀ k, ‖f k‖ ≤ 1) :
    (∫ k, f k ∂extra B) * (∫ n : ℕ, (n : ℝ) ∂B) =
      ∫ n, ∑ k ∈ Finset.range n, f k ∂B := by
  let ν : Measure (ℕ × ℕ) := B.prod Measure.count
  let E := BatchSize.eligible
  have meas : MeasurableSet E := .of_discrete
  have hν : ν E ≠ ⊤ := (BatchSize.total_eq_mean B hi).trans_ne ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (ν.restrict E) := ⟨by simpa [meas] using hν.lt_top⟩
  have int : Integrable (fun x : ℕ × ℕ => f x.2) (ν.restrict E) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun x => bound x.2)
  rw [extra, integral_map measurable_snd.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    BatchSize.individuals, ProbabilityTheory.cond, integral_smul_measure, BatchSize.total_eq_mean B hi,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le, smul_eq_mul]
  change ((∫ n : ℕ, (n : ℝ) ∂B)⁻¹ * (∫ x in E, f x.2 ∂ν)) * _ = _
  rw [mul_right_comm, inv_mul_cancel₀ hm.ne',one_mul,←integral_indicator meas]
  rw [integral_prod _ ((integrable_indicator_iff meas).mpr int)]
  apply integral_congr_ae
  apply ae_of_all
  intro n
  have hf : (fun k => E.indicator (fun x : ℕ × ℕ => f x.2) (n,k)) =
      (Finset.range n : Set ℕ).indicator f := by
    funext k; simp [Set.indicator,E,BatchSize.eligible]
  change (∫ k, E.indicator (fun x : ℕ × ℕ => f x.2) (n,k) ∂Measure.count) = _
  have fint : IntegrableOn f (Finset.range n) Measure.count :=
    Measure.integrableOn_of_bounded (by simp) Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ bound)
  rw [hf,integral_indicator (Finset.range n).measurableSet,setIntegral_finset _ fint]
  simp

/-- Equation (6.7.7), including the nondivided identity at z=1. -/
theorem pgf [IsProbabilityMeasure B] (hi : Integrable (fun n : ℕ => (n : ℝ)) B)
    (hm : 0 < ∫ n : ℕ, (n : ℝ) ∂B) {z : ℝ} (hz : z ∈ Icc 0 1) :
    (1-z) * ((∫ k, z^k ∂extra B) * (∫ n : ℕ, (n : ℝ) ∂B)) = 1 - ∫ n, z^n ∂B := by
  have bound (n : ℕ) : ‖z^n‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 hz.2
  have h := label_integral B hi hm (fun k => z^k) bound
  rw [h,←integral_const_mul]
  have geom (n : ℕ) : (1-z)*(∑ k ∈ Finset.range n,z^k) = 1-z^n := by
    linear_combination -mul_geom_sum z n
  simp_rw [geom]
  rw [integral_sub (integrable_const _) (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ bound))]
  simp

end LeanQueueingTheory.Queue.VacationBacklog
