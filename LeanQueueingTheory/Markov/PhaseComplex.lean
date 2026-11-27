import LeanQueueingTheory.Markov.PhaseTransforms
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The PH Laplace transform on the closed complex right half-plane

Integration of the derivative of the discounted transition probabilities
gives the resolvent directly, including on the imaginary axis.
-/
namespace LeanQueueingTheory.Markov.PhaseType.Representation
open Matrix NormedSpace MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (R : Representation I)

noncomputable def discounted (z : ℂ) (t : ℝ) (i j : I) : ℂ :=
  Complex.exp (-z*t) * (exp (t • R.generator) i j:ℝ)

noncomputable def integralBlock (z : ℂ) : Matrix I I ℂ := fun i j => ∫ t in Ioi (0:ℝ), R.discounted z t i j

private theorem discount_norm {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) : ‖Complex.exp (-z*t)‖ ≤ 1 := by
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht

private theorem entry_continuous (i j : I) : Continuous (fun t : ℝ => exp (t • R.generator) i j) :=
  (continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) R.generator t).continuousAt)).matrix_elem i j

private theorem entry_decay (i j : I) : Tendsto (fun t : ℝ => exp (t • R.generator) i j) atTop (𝓝 0) := by
  have h := R.integrable_decay (s := 0) le_rfl 0
  simpa only [weighted,pow_zero,one_smul,shifted,zero_smul,sub_zero,Matrix.zero_apply] using
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.2 i) j

theorem discounted_integrable {z : ℂ} (hz : 0 ≤ z.re) (i j : I) :
    IntegrableOn (fun t => R.discounted z t i j) (Ioi 0) := by
  let F : Matrix I I ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have h := F.integrable_comp (R.integrable_decay (s := 0) le_rfl 0).1
  have hi : IntegrableOn (fun t : ℝ => exp (t • R.generator) i j) (Ioi 0) := by
    change Integrable (fun t => F (exp (t • R.generator))) _
    simpa only [Function.comp_def,weighted,pow_zero,one_smul,shifted,zero_smul,sub_zero] using h
  have meas : Continuous (fun t => R.discounted z t i j) :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-z*t))).mul
      (Complex.continuous_ofReal.comp (R.entry_continuous i j))
  apply hi.norm.mono' meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  rw [discounted,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (discount_norm hz ht.le)

private theorem discounted_limit {z : ℂ} (hz : 0 ≤ z.re) (i j : I) :
    Tendsto (fun t => R.discounted z t i j) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_zero_iff_norm_tendsto_zero.mp (R.entry_decay i j))
    (Eventually.of_forall fun t => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [discounted,norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (discount_norm hz ht)

private theorem discounted_deriv (z : ℂ) (i j : I) (t : ℝ) :
    HasDerivAt (fun u => R.discounted z u i j)
      ((∑ k, R.discounted z t i k*(R.generator k j:ℝ)) - z*R.discounted z t i j) t := by
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp_smul_const (𝕂 := ℝ) R.generator t) i) j
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  have lin := Complex.ofRealCLM.hasDerivAt (x := t)
  have e := (lin.const_mul (-z)).cexp
  convert! e.mul hc using 1
  simp only [discounted,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,
    Complex.ofRealCLM_apply,Function.comp_apply,Complex.ofReal_one,mul_one]
  ring_nf

theorem integralBlock_inverse {z : ℂ} (hz : 0 ≤ z.re) :
    R.integralBlock z * (z • (1 : Matrix I I ℂ) - R.generator.map Complex.ofReal) = 1 := by
  ext i j
  let D := fun t : ℝ => (∑ k, R.discounted z t i k*(R.generator k j:ℝ)) - z*R.discounted z t i j
  have hi (k : I) : IntegrableOn (fun t => R.discounted z t i k*(R.generator k j:ℝ)) (Ioi 0) :=
    (R.discounted_integrable hz i k).mul_const _
  have hs := integrable_finsetSum Finset.univ (fun k _ => hi k)
  have hd := (R.discounted_integrable hz i j).const_mul z
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun t _ => R.discounted_deriv z i j t) (hs.sub hd) (R.discounted_limit hz i j)
  rw [integral_sub hs hd,integral_finsetSum Finset.univ (fun k _ => hi k),integral_const_mul] at eq
  simp only [integral_mul_const,discounted,Complex.ofReal_zero,mul_zero,Complex.exp_zero,zero_smul,exp_zero,one_mul,zero_sub] at eq
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  change z * R.integralBlock z i j - (∑ k, R.integralBlock z i k * (R.generator k j:ℝ)) = _
  have eq' : (∑ k, R.integralBlock z i k * (R.generator k j:ℝ)) - z * R.integralBlock z i j = -((1 : Matrix I I ℝ) i j:ℝ) := eq
  simp only [Matrix.one_apply,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] at eq' ⊢
  linear_combination -eq'

theorem complex_transform {z : ℂ} (hz : 0 ≤ z.re) :
    (∫ t, Complex.exp (-z*t) ∂R.lifetime) =
      (fun i => (R.initial i : ℂ)) ⬝ᵥ (((z • (1 : Matrix I I ℂ)-R.generator.map Complex.ofReal)⁻¹) *ᵥ
        (fun j => (R.exitRate j:ℂ))) := by
  let A := z • (1 : Matrix I I ℂ)-R.generator.map Complex.ofReal
  have id := R.integralBlock_inverse hz
  have hA : IsUnit A := IsUnit.of_mul_eq_one_right _ id
  have inv : R.integralBlock z = A⁻¹ := by
    calc
      _ = R.integralBlock z*(A*A⁻¹) := by rw [mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA),mul_one]
      _ = _ := by rw [← mul_assoc,id,one_mul]
  rw [show z • (1 : Matrix I I ℂ)-R.generator.map Complex.ofReal = A from rfl,← inv,lifetime,
    integral_withDensity_eq_integral_toReal_smul R.density_continuous.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  let f := fun (i j : I) (t : ℝ) => (R.initial i:ℂ)*(R.discounted z t i j*(R.exitRate j:ℂ))
  have hi (i j : I) : IntegrableOn (f i j) (Ioi 0) := ((R.discounted_integrable hz i j).mul_const _).const_mul _
  calc
    _ = ∫ t in Ioi (0:ℝ), ∑ i, ∑ j, f i j t := by
      apply integral_congr_ae
      filter_upwards [R.positive_ae] with t ht
      rw [ENNReal.toReal_ofReal ht,Complex.real_smul]
      simp only [density,pairing_eq,mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,
        Finset.sum_mul,Finset.mul_sum,f,discounted]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
      simp only [f,integral_const_mul,integral_mul_const,mulVec,dotProduct,Finset.mul_sum,integralBlock]

end LeanQueueingTheory.Markov.PhaseType.Representation
