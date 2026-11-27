import LeanQueueingTheory.Markov.FiniteExponentialKernel
import LeanQueueingTheory.Queue.PeriodTransform

/-! # Terminal and discounted occupation laws of a finite chain during a random period -/
namespace LeanQueueingTheory.Markov
open MeasureTheory ProbabilityTheory Matrix NormedSpace Set
open scoped NNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

structure PeriodLaw where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  supported : ∀ᵐ t ∂law, 0≤t
  finiteMean : Integrable (fun t => t) law
attribute [instance] PeriodLaw.probability

namespace ConservativeGenerator
variable {I : Type*} [Fintype I] [DecidableEq I] (C : ConservativeGenerator I)

theorem exp_continuous : Continuous (fun t : ℝ => exp (t • C.G)) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) C.G t).continuousAt

theorem exp_stochastic {t : ℝ} (ht : 0≤t) (i : I) :
    (∀ j, 0≤exp (t • C.G) i j) ∧ ∑ j, exp (t • C.G) i j = 1 := by
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have eq (j : I) := C.transition_eq t.toNNReal i j
  simp only [Real.coe_toNNReal _ ht] at eq
  let : IsProbabilityMeasure (Uniformization.transition C.kernel C.rate t.toNNReal i) :=
    inferInstanceAs (IsProbabilityMeasure (Uniformization.mix C.kernel (Probability.Poisson.countLaw C.rate t.toNNReal) i))
  simp_rw [←eq]
  exact ⟨fun _ => measureReal_nonneg,by rw [sum_measureReal_singleton,Finset.coe_univ]; simp⟩

theorem contraction {t : ℝ} (ht : 0≤t) : ‖exp (t • C.G)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  change (Finset.univ.sup (fun i : I => ∑ j, ‖exp (t • C.G) i j‖₊)) ≤ (1:ℝ≥0)
  apply Finset.sup_le
  intro i _
  change ((∑ j, ‖exp (t • C.G) i j‖₊ : ℝ≥0):ℝ) ≤ 1
  simp only [NNReal.coe_sum,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg ((C.exp_stochastic ht i).1 _)]
  exact (C.exp_stochastic ht i).2.le

variable (D : PeriodLaw)
noncomputable def terminal := ∫ t : ℝ, exp (t • C.G) ∂D.law
noncomputable def residual (θ : ℝ) := ∫ t, Queue.PeriodTransform.occupation C.G θ t ∂D.law
noncomputable def durationTransform (θ : ℝ) := ∫ t, Real.exp (-θ*t) ∂D.law

theorem integrable_endpoint : Integrable (fun t : ℝ => exp (t • C.G)) D.law :=
  (integrable_const (1:ℝ)).mono' C.exp_continuous.aestronglyMeasurable
    (D.supported.mono fun _ h => C.contraction h)

theorem terminal_entry (i j : I) : C.terminal D i j = ∫ t, exp (t • C.G) i j ∂D.law := by
  let L : Matrix I I ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact (L.integral_comp_comm (C.integrable_endpoint D)).symm

theorem terminal_stochastic (i : I) : (∀ j, 0≤C.terminal D i j) ∧ ∑ j, C.terminal D i j = 1 := by
  have he (j : I) : Integrable (fun t : ℝ => exp (t • C.G) i j) D.law :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).integrable_comp (C.integrable_endpoint D)
  simp_rw [C.terminal_entry D]
  refine ⟨fun j => integral_nonneg_of_ae (D.supported.mono fun _ h => (C.exp_stochastic h i).1 j),?_⟩
  rw [←integral_finsetSum _ (fun j _ => he j)]
  exact (integral_congr_ae (D.supported.mono fun _ h => (C.exp_stochastic h i).2)).trans (by simp)

theorem occupation_continuous (θ : ℝ) : Continuous (Queue.PeriodTransform.occupation C.G θ) := by
  let g := fun u : ℝ => Real.exp (θ*u) • exp (u • C.G)
  have cg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul C.exp_continuous
  have h : Queue.PeriodTransform.occupation C.G θ = fun l =>
      Real.exp (-θ*l) • ∫ u in (0:ℝ)..l, g u := by
    funext l
    rw [Queue.PeriodTransform.occupation,←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr; intro u _
    simp only [g,smul_smul,←Real.exp_add]
    congr 2; ring
  rw [h]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (intervalIntegral.continuous_primitive (fun _ _ => cg.intervalIntegrable ..) 0)

theorem occupation_bound {θ l : ℝ} (hθ : 0≤θ) (hl : 0≤l) :
    ‖Queue.PeriodTransform.occupation C.G θ l‖ ≤ l := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := l) (C := (1:ℝ))
    (f := fun u : ℝ => Real.exp (θ*(u-l)) • exp (u • C.G)) (fun u hu => by
      rw [uIoc_of_le hl] at hu
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_one₀ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ (sub_nonpos.mpr hu.2)))
        (norm_nonneg _) (C.contraction hu.1.le))
  simpa only [Queue.PeriodTransform.occupation,sub_zero,abs_of_nonneg hl,one_mul] using h

theorem residual_balance {θ : ℝ} (hθ : 0≤θ) :
    C.residual D θ * (θ • (1:Matrix I I ℝ)+C.G) = C.terminal D - durationTransform D θ • 1 := by
  apply Queue.PeriodTransform.random_period
  · exact D.finiteMean.mono' (C.occupation_continuous θ).aestronglyMeasurable
      (D.supported.mono fun _ h => C.occupation_bound hθ h)
  · exact C.integrable_endpoint D
  · apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [D.supported] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) ht)

end ConservativeGenerator
end LeanQueueingTheory.Markov
