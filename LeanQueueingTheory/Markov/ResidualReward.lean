import LeanQueueingTheory.Markov.ResidualDurationLaw

/-! # Residual duration weighted by a population drift, with only a first period moment -/
namespace LeanQueueingTheory.Markov.ConservativeGenerator
open MeasureTheory Matrix Set NormedSpace
open scoped ENNReal NNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (C : ConservativeGenerator I) (D : PeriodLaw)

noncomputable def firstMoment (ν : Measure ℝ≥0) := ∫⁻ x : ℝ≥0,(x:ℝ≥0∞) ∂ν

noncomputable def integratedResidual (t : ℝ) : Matrix I I ℝ :=
  ∫ u in (0:ℝ)..t,(t-u) • exp (u • C.G)

private theorem continuous_integrand (t : ℝ) : Continuous (fun u : ℝ => (t-u) • exp (u • C.G)) :=
  (continuous_const.sub continuous_id).smul C.exp_continuous

theorem residual_entry_fixed (t : ℝ) (i j : I) : C.integratedResidual t i j=
    ∫ u in (0:ℝ)..t,(t-u)*exp (u • C.G) i j := by
  let F : Matrix I I ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact (F.intervalIntegral_comp_comm ((continuous_integrand C t).intervalIntegrable 0 t)).symm

theorem residual_first (i j : I) :
    firstMoment (C.residualLaw D i j)=∫⁻ t,ENNReal.ofReal (C.integratedResidual t i j) ∂D.law := by
  rw [firstMoment,residual_test _ _ _ _ _ (by fun_prop)]
  apply lintegral_congr_ae; filter_upwards [D.supported] with t ht
  rw [C.residual_entry_fixed,intervalIntegral.integral_of_le ht]
  let F : Matrix I I ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have cont : Continuous (fun u : ℝ => (t-u)*exp (u • C.G) i j) := F.continuous.comp (continuous_integrand C t)
  have nn (u : ℝ) (hu : u∈Ioc 0 t) := mul_nonneg (sub_nonneg.mpr hu.2) ((C.exp_stochastic hu.1.le i).1 j)
  rw [ofReal_integral_eq_lintegral_ofReal (cont.intervalIntegrable 0 t).1 ((ae_restrict_mem measurableSet_Ioc).mono nn)]
  apply lintegral_congr_ae; filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hu.2),mul_comm]; rfl

/-- Right multiplication by the generator eliminates the potentially
quadratic-in-time term in the integral. -/
theorem drift_fixed (t : ℝ) :
    C.integratedResidual t * C.G=Queue.PeriodTransform.occupation C.G 0 t-t • (1:Matrix I I ℝ) := by
  let f := fun u : ℝ => (t-u) • exp (u • C.G)
  let y := fun u : ℝ => (t-u) • (exp (u • C.G)*C.G)
  have cy : Continuous y := (continuous_const.sub continuous_id).smul (C.exp_continuous.mul continuous_const)
  have hd (u : ℝ) : HasDerivAt f (y u-exp (u • C.G)) u := by
    have h:=((hasDerivAt_const u t).sub (hasDerivAt_id u)).smul (hasDerivAt_exp_smul_const (𝕂:=ℝ) C.G u)
    convert! h using 1
    simp [y,sub_eq_add_neg]
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun u _ => hd u) ((cy.sub C.exp_continuous).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub (cy.intervalIntegrable 0 t) (C.exp_continuous.intervalIntegrable 0 t)] at e
  simp only [f,sub_self,zero_smul,sub_zero,exp_zero,zero_sub] at e
  have mulint : C.integratedResidual t*C.G=∫ u in (0:ℝ)..t,y u := by
    let M:=(ContinuousLinearMap.mul ℝ (Matrix I I ℝ)).flip C.G
    have e:=M.intervalIntegral_comp_comm (μ:=volume) ((continuous_integrand C t).intervalIntegrable 0 t)
    change (∫ u in (0:ℝ)..t,((t-u) • exp (u • C.G))*C.G)=C.integratedResidual t*C.G at e
    simpa only [Matrix.smul_mul,y] using e.symm
  rw [mulint]
  simp only [Queue.PeriodTransform.occupation,zero_mul,Real.exp_zero,one_smul]
  rw [sub_eq_iff_eq_add] at e
  simpa only [sub_eq_add_neg,add_comm] using e

end LeanQueueingTheory.Markov.ConservativeGenerator
