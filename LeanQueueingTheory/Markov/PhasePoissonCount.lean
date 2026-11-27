import LeanQueueingTheory.Markov.DiscretePH
import LeanQueueingTheory.Markov.PhaseTransforms
import LeanQueueingTheory.Probability.MixedPoisson

/-! # Counts of Poisson arrivals during a PH lifetime (Theorem 7.8) -/
namespace LeanQueueingTheory.Markov.PhaseType.Representation
open Matrix NormedSpace MeasureTheory ProbabilityTheory Set
open scoped NNReal Matrix.Norms.Operator ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (R : Representation I)

noncomputable def resolvent (r : ℝ≥0) := (-(shifted R.generator r))⁻¹
noncomputable def countStep (r : ℝ≥0) := (r:ℝ) • R.resolvent r

theorem resolvent_nonneg (r : ℝ≥0) (i j : I) : 0 ≤ R.resolvent r i j := by
  let L : Matrix I I ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have h := L.integral_comp_comm (R.integrable_decay r.coe_nonneg 0).1
  change (∫ t in Ioi (0:ℝ), weighted (shifted R.generator r) 0 t i j) = L (kernelMoment (shifted R.generator r) 0) at h
  rw [R.kernel_moments r.coe_nonneg 0] at h
  simp only [Nat.factorial_zero,Nat.cast_one,one_smul,zero_add,pow_one] at h
  change _ = R.resolvent r i j at h
  rw [← h]
  apply integral_nonneg_of_ae
  obtain ⟨_,_,_,_,nn⟩ := exponential_bound _ R.off_diag R.row_sum R.nonsingular
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  simp only [weighted,pow_zero,shifted_exp,Matrix.smul_apply,smul_eq_mul,one_mul]
  exact mul_nonneg (Real.exp_pos _).le (nn t ht.le i j).1

theorem count_complement (r : ℝ≥0) : 1-R.countStep r = R.resolvent r * (-R.generator) := by
  have h := nonsing_inv_mul (-(shifted R.generator r)) ((-(shifted R.generator r)).isUnit_iff_isUnit_det.mp
    (R.resolvent_unit r.coe_nonneg))
  change R.resolvent r * (-(shifted R.generator r)) = 1 at h
  rw [show -(shifted R.generator r) = (r:ℝ) • 1 + (-R.generator) by simp [shifted,sub_eq_add_neg,add_comm],
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one] at h
  change 1 - (r:ℝ) • R.resolvent r = _
  rw [← h]; abel

theorem count_exit (r : ℝ≥0) :
    (1-R.countStep r) *ᵥ (fun _ => (1:ℝ)) = R.resolvent r *ᵥ R.exitRate := by
  rw [R.count_complement,← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec,dotProduct,exitRate]

theorem count_nonneg (r : ℝ≥0) (i j : I) : 0 ≤ R.countStep r i j :=
  mul_nonneg r.coe_nonneg (R.resolvent_nonneg r i j)

theorem count_row (r : ℝ≥0) (i : I) : ∑ j, R.countStep r i j ≤ 1 := by
  have h := congrFun (R.count_exit r) i
  have nn : 0 ≤ (R.resolvent r *ᵥ R.exitRate) i :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (R.resolvent_nonneg r i j) (R.exitRate_nonneg j))
  rw [sub_mulVec,one_mulVec] at h
  change 1 - ((R.countStep r) *ᵥ (fun _ => 1)) i = (R.resolvent r *ᵥ R.exitRate) i at h
  rw [← h] at nn
  simpa [mulVec,dotProduct] using nn

noncomputable def discreteCount (r : ℝ≥0) : DiscretePH I where
  step := R.countStep r
  nonneg := R.count_nonneg r
  row_le := R.count_row r
  proper := by
    rw [R.count_complement]
    exact (Matrix.isUnit_nonsing_inv_iff.mpr (R.resolvent_unit r.coe_nonneg)).mul R.nonsingular.neg
  initial := (fun i => (R.initial i : ℝ)) ᵥ* R.countStep r
  initial_nonneg j := Finset.sum_nonneg (fun i _ => mul_nonneg (R.initial i).coe_nonneg (R.count_nonneg r i j))
  subprob := by
    have h : ∑ i, (R.initial i:ℝ) = 1 := by exact_mod_cast R.normalized
    simp only [vecMul,dotProduct,Finset.sum_comm (γ := I),← Finset.mul_sum]
    rw [← h]
    exact Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (R.initial i).coe_nonneg (R.count_row r i))

theorem discreteCount_exit (r : ℝ≥0) : (R.discreteCount r).exit = R.resolvent r *ᵥ R.exitRate :=
  ((R.discreteCount r).exit_eq).trans (R.count_exit r)

theorem discreteCount_mass (r : ℝ≥0) (n : ℕ) :
    (R.discreteCount r).mass n = R.pairing R.exitRate ((R.countStep r)^n * R.resolvent r) := by
  let a := fun i => (R.initial i:ℝ)
  have ha : ∑ i, a i = 1 := by dsimp only [a]; exact_mod_cast R.normalized
  cases n with
  | zero =>
    rw [pow_zero,one_mul,pairing_eq,← R.discreteCount_exit,(R.discreteCount r).exit_eq,sub_mulVec,one_mulVec,
      dotProduct_sub,dotProduct_mulVec]
    change 1 - (∑ i, (a ᵥ* R.countStep r) i) = (a ⬝ᵥ (fun _ => 1)) - ((a ᵥ* R.countStep r) ⬝ᵥ (fun _ => 1))
    simp [dotProduct,ha]
  | succ n =>
    rw [pairing_eq,pow_succ',mul_assoc,← mulVec_mulVec,dotProduct_mulVec,← mulVec_mulVec,← R.discreteCount_exit]
    rfl

theorem count_mixture (r : ℝ≥0) (n : ℕ) :
    (∫ t, Real.exp (-(r:ℝ)*t)*((r:ℝ)*t)^n/n.factorial ∂R.lifetime) = (R.discreteCount r).mass n := by
  calc
    _ = ((r:ℝ)^n/n.factorial)*(∫ t, t^n*Real.exp (-(r:ℝ)*t) ∂R.lifetime) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by dsimp only; rw [mul_pow]; ring)
    _ = _ := by
      rw [R.discounted_moment r.coe_nonneg,R.discreteCount_mass,countStep,smul_pow,smul_mul_assoc,← pow_succ,map_smul]
      change _ = (r:ℝ)^n * R.pairing R.exitRate ((R.resolvent r)^(n+1))
      unfold resolvent
      field_simp

/-- The entire mixed Poisson law, including its mass at zero. -/
theorem poisson_count_law (r : ℝ≥0) :
    Probability.Randomization.arrivals r ∘ₘ (R.lifetime.map Real.toNNReal) = (R.discreteCount r).pmf.toMeasure := by
  apply Measure.ext_of_singleton
  intro n
  rw [Probability.Randomization.mixed_mass,lintegral_map (by fun_prop) (by fun_prop),PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change _ = ENNReal.ofReal ((R.discreteCount r).mass n)
  rw [← R.count_mixture]
  have hi : Integrable (fun t : ℝ => Real.exp (-(r:ℝ)*t)*((r:ℝ)*t)^n/n.factorial) R.lifetime := by
    apply ((R.integrable_moment n).const_mul ((r:ℝ)^n/n.factorial)).mono' (by fun_prop)
    filter_upwards [R.lifetime_supported] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow]
    have he : Real.exp (-(r:ℝ)*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [r.coe_nonneg])
    calc
      _ ≤ 1*((r:ℝ)^n*t^n)/n.factorial := by gcongr
      _ = _ := by ring
  rw [ofReal_integral_eq_lintegral_ofReal hi (R.lifetime_supported.mono (fun t ht => by positivity))]
  apply lintegral_congr_ae
  filter_upwards [R.lifetime_supported] with t ht
  simp [NNReal.coe_mul,Real.coe_toNNReal _ ht,neg_mul]

end LeanQueueingTheory.Markov.PhaseType.Representation
