import LeanQueueingTheory.ContinuousTime.RenewalTailMeasure

/-! # Moments of integrated-tail measures and of the equilibrium first delay -/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Set
open scoped ENNReal MeasureTheory

theorem tail_lintegral (M : Measure ℝ) [SFinite M] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂tailMeasure M) = ∫⁻ u, (∫⁻ y in Ico 0 u, f y) ∂M := by
  have eq (y : ℝ) : survivalDensity M y * f y =
      ∫⁻ u, (Ico 0 u).indicator f y ∂M := by
    by_cases hy : 0 ≤ y
    · have e (u : ℝ) : (Ico 0 u).indicator f y = (Ioi y).indicator (fun _ => f y) u := by
        simp [indicator_apply,hy]
      simp_rw [e, lintegral_indicator_const measurableSet_Ioi]
      simp [survivalDensity, hy, mul_comm]
    · simp [survivalDensity, hy]
  have m : Measurable (fun z : ℝ × ℝ => (Ico 0 z.2).indicator f z.1) :=
    (hf.comp measurable_fst).indicator ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd))
  rw [tailMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_survivalDensity M) hf]
  simp only [Pi.mul_apply,eq]
  rw [lintegral_lintegral_swap (show AEMeasurable _ (volume.prod M) from m.aemeasurable)]
  simp_rw [lintegral_indicator measurableSet_Ico]

theorem tail_power (M : Measure ℝ) [SFinite M] (hn : ∀ᵐ u ∂M, 0 ≤ u) (n : ℕ)
    (hi : Integrable (fun u : ℝ => u^(n+1)) M) :
    Integrable (fun u : ℝ => u^n) (tailMeasure M) ∧
      (∫ u, u^n ∂tailMeasure M) = (∫ u, u^(n+1) ∂M)/(n+1) := by
  let f := fun y : ℝ => ENNReal.ofReal (y^n)
  have slice (u : ℝ) (hu : 0 ≤ u) :
      (∫⁻ y in Ico 0 u, f y) = ENNReal.ofReal (u^(n+1)/(n+1)) := by
    rw [restrict_Ico_eq_restrict_Ioc]
    change (∫⁻ y in Ioc 0 u, ENNReal.ofReal (y^n)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y : ℝ => y^n) (continuous_id.pow n).integrableOn_Ioc
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => pow_nonneg hy.1.le n),
      ← intervalIntegral.integral_of_le hu, integral_pow]
    simp
  have nn := hn.mono fun _ hu => pow_nonneg hu (n+1)
  have nonneg := (tailMeasure_nonneg M).mono fun _ hx => pow_nonneg hx n
  have eq : (∫⁻ y, ENNReal.ofReal (y^n) ∂tailMeasure M) =
      ENNReal.ofReal ((∫ u, u^(n+1) ∂M)/(n+1)) := by
    change (∫⁻ y, f y ∂tailMeasure M) = _
    rw [tail_lintegral M (show Measurable f by dsimp [f]; fun_prop), lintegral_congr_ae (hn.mono slice),
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (nn.mono fun _ hu => div_nonneg hu (by positivity)),
      integral_div]
  have I : Integrable (fun y : ℝ => y^n) (tailMeasure M) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) nonneg).mp
    exact eq.trans_ne ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal I nonneg] at eq
  refine ⟨I, ?_⟩
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae nonneg),ENNReal.toReal_ofReal
    (div_nonneg (integral_nonneg_of_ae nn) (by positivity : 0 ≤ (n:ℝ)+1))] using congrArg ENNReal.toReal eq

theorem residual_second (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ u ∂μ, 0 < u)
    (hi : Integrable (fun u : ℝ => u) μ) (hm : 0 < ∫ u, u ∂μ)
    (h₃ : Integrable (fun u : ℝ => u^3) μ) :
    Integrable (fun u : ℝ => u^2) (EquilibriumInterval.residualLaw μ) ∧
      (∫ u, u^2 ∂EquilibriumInterval.residualLaw μ) = (∫ u, u^3 ∂μ)/(3*∫ u, u ∂μ) := by
  rw [residual_density μ hp hi hm]
  obtain ⟨I,E⟩ := tail_power μ (hp.mono fun _ h => h.le) 2 h₃
  refine ⟨I.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'),?_⟩
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le, smul_eq_mul]
  change _ * (∫ u, u^2 ∂tailMeasure μ) = _
  rw [E]
  norm_num
  ring

end LeanQueueingTheory.ContinuousTime.Renewal
