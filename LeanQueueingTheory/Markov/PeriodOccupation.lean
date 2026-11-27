import LeanQueueingTheory.Markov.RandomPeriod

/-! # Nonnegative occupation entries and the full row at zero discount -/
namespace LeanQueueingTheory.Markov.ConservativeGenerator
open MeasureTheory ProbabilityTheory Matrix NormedSpace Set
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (C : ConservativeGenerator I) (D : PeriodLaw)

theorem integrable_occupation {θ : ℝ} (hθ : 0≤θ) : Integrable (Queue.PeriodTransform.occupation C.G θ) D.law :=
  D.finiteMean.mono' (C.occupation_continuous θ).aestronglyMeasurable
    (D.supported.mono fun _ h => C.occupation_bound hθ h)

theorem residual_entry {θ : ℝ} (hθ : 0≤θ) (i j : I) :
    C.residual D θ i j = ∫ t, (∫ u in (0:ℝ)..t, Real.exp (θ*(u-t))*exp (u • C.G) i j) ∂D.law := by
  let F : Matrix I I ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have e := F.integral_comp_comm (C.integrable_occupation D hθ)
  change (∫ t, F (Queue.PeriodTransform.occupation C.G θ t) ∂D.law) = C.residual D θ i j at e
  rw [←e]
  apply integral_congr_ae; apply ae_of_all; intro t
  have h : Continuous (fun u : ℝ => Real.exp (θ*(u-t)) • exp (u • C.G)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul C.exp_continuous
  exact (F.intervalIntegral_comp_comm (h.intervalIntegrable 0 t)).symm

theorem residual_nonneg {θ : ℝ} (hθ : 0≤θ) (i j : I) : 0≤C.residual D θ i j := by
  rw [C.residual_entry D hθ]
  apply integral_nonneg_of_ae
  filter_upwards [D.supported] with t ht
  exact intervalIntegral.integral_nonneg ht fun u hu => mul_nonneg (Real.exp_pos _).le ((C.exp_stochastic hu.1 i).1 j)

theorem time_row (i : I) : ∑ j, C.residual D 0 i j = ∫ t, t ∂D.law := by
  let F : Matrix I I ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun M := ∑ j, M i j
      map_add' := fun a b => Finset.sum_add_distrib
      map_smul' := fun r a => (Finset.mul_sum ..).symm }
  have e := F.integral_comp_comm (C.integrable_occupation D (θ := 0) le_rfl)
  change (∫ t, F (Queue.PeriodTransform.occupation C.G 0 t) ∂D.law) = ∑ j, C.residual D 0 i j at e
  rw [←e]
  apply integral_congr_ae
  filter_upwards [D.supported] with t ht
  simp only [Queue.PeriodTransform.occupation,zero_mul,Real.exp_zero,one_smul]
  rw [←F.intervalIntegral_comp_comm (C.exp_continuous.intervalIntegrable 0 t)]
  calc
    _ = ∫ _u in (0:ℝ)..t, (1:ℝ) := intervalIntegral.integral_congr fun u hu =>
      (C.exp_stochastic (show 0≤u from (uIcc_of_le ht ▸ hu).1) i).2
    _ = _ := by simp


/-- At a strictly positive mean duration every initial state receives positive
expected occupation, even when the generator is reducible. -/
theorem diagonal_time_pos (mean : 0 < ∫ t,t ∂D.law) (i : I) : 0 < C.residual D 0 i i := by
  let f := fun u : ℝ => exp (u • C.G) i i
  let F := fun t : ℝ => ∫ u in (0:ℝ)..t, f u
  have cont : Continuous f := (continuous_apply i).comp ((continuous_apply i).comp C.exp_continuous)
  have nonneg {t : ℝ} (ht : 0≤t) : 0≤F t :=
    intervalIntegral.integral_nonneg ht fun u hu => (C.exp_stochastic hu.1 i).1 i
  have pos {t : ℝ} (ht : 0<t) : 0<F t := intervalIntegral.integral_pos ht cont.continuousOn
    (fun u hu => (C.exp_stochastic hu.1.le i).1 i) ⟨0,⟨le_rfl,ht.le⟩,by simp [f]⟩
  let L : Matrix I I ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i i)
  have E (t : ℝ) : L (Queue.PeriodTransform.occupation C.G 0 t) = F t := by
    simp only [Queue.PeriodTransform.occupation,zero_mul,Real.exp_zero,one_smul]
    exact (L.intervalIntegral_comp_comm (C.exp_continuous.intervalIntegrable 0 t)).symm
  have int : Integrable F D.law := (L.integrable_comp (C.integrable_occupation D (θ := 0) le_rfl)).congr
    (ae_of_all _ E)
  rw [C.residual_entry D le_rfl]; simp only [zero_mul,Real.exp_zero,one_mul]
  change 0 < ∫ t,F t ∂D.law
  have ae := D.supported.mono fun t ht => nonneg ht
  by_contra! hz
  have zero := (integral_eq_zero_iff_of_nonneg_ae ae int).mp (le_antisymm hz (integral_nonneg_of_ae ae))
  apply mean.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [D.supported,zero] with t ht hzero
  exact le_antisymm (le_of_not_gt fun h => (pos h).ne' hzero) ht

end LeanQueueingTheory.Markov.ConservativeGenerator
