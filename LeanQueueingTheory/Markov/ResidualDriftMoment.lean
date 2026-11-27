import LeanQueueingTheory.Markov.ResidualReward

/-! # The first residual moment sampled by increasing population marks -/
namespace LeanQueueingTheory.Markov.ConservativeGenerator
open Matrix MeasureTheory Set NormedSpace
open scoped ENNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (C : ConservativeGenerator I) (D : PeriodLaw)

theorem integrated_continuous : Continuous C.integratedResidual := by
  have e (t : ℝ) : C.integratedResidual t=t • (∫ u in (0:ℝ)..t,exp (u • C.G)) -
      (∫ u in (0:ℝ)..t,u • exp (u • C.G)) := by
    simp only [integratedResidual,sub_smul]
    rw [intervalIntegral.integral_sub (f:=fun u : ℝ => t • exp (u • C.G)) (g:=fun u : ℝ => u • exp (u • C.G)) ((C.exp_continuous.const_smul t).intervalIntegrable ..)
      ((continuous_id.smul C.exp_continuous).intervalIntegrable ..),intervalIntegral.integral_smul]
  simp_rw [funext e]
  exact (continuous_id.smul (intervalIntegral.continuous_primitive (fun a b => C.exp_continuous.intervalIntegrable a b) _)).sub
    (intervalIntegral.continuous_primitive (fun a b => (continuous_id.smul C.exp_continuous).intervalIntegrable a b) _)

noncomputable def testRow (i : I) (f : I → ℝ) : Matrix I I ℝ →L[ℝ] ℝ :=
  ∑ j,f j • LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

omit [DecidableEq I] in
theorem testRow_apply (i : I) (f : I → ℝ) (M : Matrix I I ℝ) : testRow i f M=(M *ᵥ f) i := by
  simp [testRow,_root_.sum_apply,mulVec,dotProduct,mul_comm]

theorem sampled_residual (i : I) (f : I → ℝ) (growth : ∀ j,0≤(C.G *ᵥ f) j) :
    0≤(C.residual D 0 *ᵥ f) i-(∫ t,t ∂D.law)*f i ∧
    (∑ j,firstMoment (C.residualLaw D i j)*ENNReal.ofReal ((C.G *ᵥ f) j))=
      ENNReal.ofReal ((C.residual D 0 *ᵥ f) i-(∫ t,t ∂D.law)*f i) := by
  let L:=testRow i f
  let O:=Queue.PeriodTransform.occupation C.G 0
  have ev (t : ℝ) : (C.integratedResidual t *ᵥ (C.G *ᵥ f)) i=L (O t)-t*f i := by
    rw [mulVec_mulVec,drift_fixed,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [testRow_apply]
  have meas (j : I) : Measurable (fun t => ENNReal.ofReal (C.integratedResidual t i j)) :=
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).continuous.comp C.integrated_continuous).measurable.ennreal_ofReal
  have pos (t : ℝ) (ht : 0≤t) (j : I) : 0≤C.integratedResidual t i j := by
    rw [residual_entry_fixed]
    exact intervalIntegral.integral_nonneg ht fun u hu => mul_nonneg (sub_nonneg.mpr hu.2) ((C.exp_stochastic hu.1 i).1 j)
  have hi : Integrable (fun t => L (O t)) D.law := L.integrable_comp (C.integrable_occupation D le_rfl)
  have nn (t : ℝ) (ht : 0≤t) : 0≤L (O t)-t*f i := by
    rw [←ev]; exact Finset.sum_nonneg fun j _ => mul_nonneg (pos t ht j) (growth j)
  have total : (C.residual D 0 *ᵥ f) i-(∫ t,t ∂D.law)*f i=∫ t,L (O t)-t*f i ∂D.law := by
    rw [integral_sub hi (D.finiteMean.mul_const _),integral_mul_const,L.integral_comp_comm (C.integrable_occupation D le_rfl)]
    rw [testRow_apply]; rfl
  refine ⟨total ▸ integral_nonneg_of_ae (D.supported.mono nn),?_⟩
  rw [total,ofReal_integral_eq_lintegral_ofReal (f:=fun t => L (O t)-t*f i) (hi.sub (D.finiteMean.mul_const _)) (D.supported.mono nn)]
  simp_rw [residual_first,←lintegral_mul_const _ (meas _)]
  rw [←lintegral_finsetSum _ (fun j _ => (meas j).mul_const _)]
  apply lintegral_congr_ae; filter_upwards [D.supported] with t ht
  rw [←ev, mulVec,dotProduct,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (pos t ht j) (growth j))]
  exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (pos t ht j)).symm

end LeanQueueingTheory.Markov.ConservativeGenerator
