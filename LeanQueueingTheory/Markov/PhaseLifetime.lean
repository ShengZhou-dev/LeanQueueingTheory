import LeanQueueingTheory.Markov.PhaseIntegral
import LeanQueueingTheory.Markov.PhaseConvolution
import LeanQueueingTheory.Probability.LaplaceUniqueness

/-! # The probability law determined by a finite PH representation

Differentiating the survival probability yields the absorption density.
Integration over the positive half-line normalizes it. All its scalar moments
and Laplace transforms follow from the generator resolvent.
-/
namespace LeanQueueingTheory.Markov.PhaseType.Representation
open Matrix NormedSpace MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (R : Representation I)

noncomputable def pairing (d : I → ℝ) : Matrix I I ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (fun i => (R.initial i:ℝ)) ⬝ᵥ (M *ᵥ d)
      map_add' := by intro A B; rw [add_mulVec,dotProduct_add]
      map_smul' := by intro r A; rw [smul_mulVec,dotProduct_smul]; rfl }

theorem pairing_eq (d : I → ℝ) (A : Matrix I I ℝ) :
    R.pairing d A = (fun i => (R.initial i:ℝ)) ⬝ᵥ (A *ᵥ d) := rfl

noncomputable def density (t : ℝ) := R.pairing R.exitRate (exp (t • R.generator))

theorem survival_pair (t : ℝ) : R.survival t = R.pairing (fun _ => 1) (exp (t • R.generator)) := by
  simp [survival,pairing_eq,mulVec,dotProduct]

theorem survival_zero : R.survival 0 = 1 := by
  simpa [survival,Matrix.one_apply] using (show ∑ i, (R.initial i:ℝ) = 1 by exact_mod_cast R.normalized)

theorem density_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ R.density t := by
  obtain ⟨_,_,_,_,h⟩ := exponential_bound R.generator R.off_diag R.row_sum R.nonsingular
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (R.initial i).coe_nonneg
    (Finset.sum_nonneg (fun j _ => mul_nonneg (h t ht i j).1 (R.exitRate_nonneg j))))

theorem density_continuous : Continuous R.density :=
  (R.pairing R.exitRate).continuous.comp (continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) R.generator t).continuousAt)

private theorem unshifted (k : ℕ) :
    IntegrableOn (weighted R.generator k) (Ioi 0) ∧ Tendsto (weighted R.generator k) atTop (𝓝 0) := by
  simpa [shifted] using R.integrable_decay (s := 0) le_rfl k

theorem density_integrable : IntegrableOn R.density (Ioi 0) := by
  have h := (R.pairing R.exitRate).integrable_comp (R.unshifted 0).1
  change Integrable (fun t => R.pairing R.exitRate (exp (t • R.generator))) _
  simpa only [weighted,pow_zero,one_smul,Function.comp_def] using h

theorem survival_vanishes : Tendsto R.survival atTop (𝓝 0) := by
  have h := (R.pairing (fun _ => 1)).continuous.continuousAt.tendsto.comp (R.unshifted 0).2
  simpa only [Function.comp_def,weighted,pow_zero,one_smul,map_zero,← survival_pair] using h

theorem survival_slope (t : ℝ) : HasDerivAt R.survival (-R.density t) t := by
  have hd := (R.pairing (fun _ => 1)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) R.generator t)
  have exit : R.generator *ᵥ (fun _ => (1:ℝ)) = -R.exitRate := by
    ext i; simp [mulVec,dotProduct,exitRate]
  have eq : R.pairing (fun _ => 1) (exp (t • R.generator)*R.generator) = -R.density t := by
    rw [pairing_eq,← mulVec_mulVec,exit,mulVec_neg,dotProduct_neg]
    rfl
  simpa only [Function.comp_def,← survival_pair,eq] using hd

noncomputable def lifetime : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (R.density t))

theorem density_total : (∫ t in Ioi (0:ℝ), R.density t) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => R.survival_slope t)
    R.density_integrable.neg R.survival_vanishes
  rw [integral_neg,R.survival_zero] at h
  linarith

theorem positive_ae : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ R.density t :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => R.density_nonneg ht.le

instance : IsProbabilityMeasure R.lifetime := by
  constructor
  rw [lifetime,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal R.density_integrable R.positive_ae,R.density_total,ENNReal.ofReal_one]

theorem lifetime_supported : ∀ᵐ x ∂R.lifetime, 0 ≤ x :=
  withDensity_absolutelyContinuous _ _ |>.ae_le ((ae_restrict_mem measurableSet_Ioi).mono (fun _ h => h.le))

theorem lifetime_cdf {t : ℝ} (ht : 0 ≤ t) : cdf R.lifetime t = 1-R.survival t := by
  rw [cdf_eq_real,measureReal_def,lifetime,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
  have hi := R.density_continuous.intervalIntegrable (μ := volume) 0 t
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u _ => R.survival_slope u) hi.neg
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le ht,R.survival_zero] at eq
  have pos := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := t))).mono
    (fun _ h => R.density_nonneg h.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1) pos,ENNReal.toReal_ofReal (integral_nonneg_of_ae pos)]
  linarith

theorem identify (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : ∀ t, 0 ≤ t → cdf μ t = 1 - R.survival t) : μ = R.lifetime := by
  apply Measure.eq_of_cdf
  ext t
  by_cases ht : 0 ≤ t
  · exact (hc t ht).trans (R.lifetime_cdf ht).symm
  · have h₁ := (cdf μ).mono (le_of_not_ge ht)
    have h₂ := (cdf R.lifetime).mono (le_of_not_ge ht)
    rw [hc 0 le_rfl,R.survival_zero] at h₁
    rw [R.lifetime_cdf (t := 0) le_rfl,R.survival_zero] at h₂
    linarith [cdf_nonneg μ t,cdf_nonneg R.lifetime t]

theorem discounted_moment {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    (∫ t, t^k*Real.exp (-s*t) ∂R.lifetime) =
      (k.factorial:ℝ) * R.pairing R.exitRate ((-(shifted R.generator s))⁻¹^(k+1)) := by
  rw [lifetime,integral_withDensity_eq_integral_toReal_smul R.density_continuous.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have h := (R.pairing R.exitRate).integral_comp_comm (R.integrable_decay hs k).1
  change (∫ t in Ioi (0:ℝ), R.pairing R.exitRate (weighted (shifted R.generator s) k t)) =
    R.pairing R.exitRate (kernelMoment (shifted R.generator s) k) at h
  rw [R.kernel_moments hs k,map_smul] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [R.positive_ae] with t ht
  rw [ENNReal.toReal_ofReal ht]
  simp only [weighted,shifted_exp,map_smul,smul_eq_mul,density]
  ring

end LeanQueueingTheory.Markov.PhaseType.Representation
