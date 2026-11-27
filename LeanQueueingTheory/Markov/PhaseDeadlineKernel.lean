import LeanQueueingTheory.Markov.PhaseDeadline

/-! # Integrating the deadline semigroup against one actual renewal gap -/
namespace LeanQueueingTheory.Markov.PhaseType.Deadline
open Matrix NormedSpace MeasureTheory Set
open scoped Kronecker NNReal Matrix.Norms.Operator ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (R : Representation I) (S : Representation J)

noncomputable def row (b : J → ℝ) (p : I×J) := (R.initial p.1:ℝ)*b p.2

omit [DecidableEq I] [DecidableEq J] in
theorem row_tensor (a : I → ℝ) (b : J → ℝ) (T : Matrix I I ℝ) (Q : Matrix J J ℝ) (k : I) (l : J) :
    ((fun p : I×J => a p.1*b p.2) ᵥ* (T ⊗ₖ Q)) (k,l) = (a ᵥ* T) k * (b ᵥ* Q) l := by
  change (∑ p : I×J, (a p.1*b p.2)*(T p.1 k*Q p.2 l)) = _
  rw [Fintype.sum_prod_type]
  unfold vecMul dotProduct
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem one_gap (b : J → ℝ) {t : ℝ} (ht : 0 ≤ t) (k : I) (l : J) :
    (row R b ᵥ* (exp (t • G R S)*B R (J := J))) (k,l) =
      R.density t * row R (b ᵥ* exp (t • S.generator)) (k,l) := by
  rw [G,exp_sumGenerator _ _ ht,B,←mul_kronecker_mul,Matrix.mul_one]
  change ((fun p : I×J => (R.initial p.1:ℝ)*b p.2) ᵥ* _) (k,l) = _
  rw [row_tensor (fun i => (R.initial i:ℝ)) b _ _ k l]
  let restartMatrix : Matrix I I ℝ := R.restart
  have he : ((fun i => (R.initial i:ℝ)) ᵥ* (exp (t • R.generator) * restartMatrix)) k =
      R.density t*(R.initial k:ℝ) := by
    rw [← vecMul_vecMul]
    change (∑ j, ((fun i => (R.initial i:ℝ)) ᵥ* exp (t • R.generator)) j * (R.exitRate j*(R.initial k:ℝ))) = _
    simp_rw [←mul_assoc,←Finset.sum_mul]
    rw [Representation.density,Representation.pairing_eq,dotProduct_mulVec]
    rfl
  rw [he]; unfold row; ring

/-- Reduced deadline kernel from a single independent waiting time. -/
noncomputable def gapStep : Matrix J J ℝ := fun j l => ∫ t, exp (t • S.generator) j l ∂R.lifetime

theorem exp_integrable_law {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 ≤ t) (j l : J) :
    Integrable (fun t => exp (t • S.generator) j l) μ := by
  obtain ⟨w,b,hb,hw,h⟩ := exponential_bound S.generator S.off_diag S.row_sum S.nonsingular
  have hm := (continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) S.generator t).continuousAt)).matrix_elem j l
  apply Integrable.of_bound hm.aestronglyMeasurable (w j)
  filter_upwards [hμ] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (h t ht j l).1]
  exact (h t ht j l).2.trans (mul_le_of_le_one_right (zero_le_one.trans (hw j))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ht)))

theorem expectation_row (b : J → ℝ) (l : J) :
    (∫ t, (b ᵥ* exp (t • S.generator)) l ∂R.lifetime) = (b ᵥ* gapStep R S) l := by
  simp only [vecMul,dotProduct,gapStep,integral_finsetSum _ (fun j _ => (exp_integrable_law S R.lifetime_supported j l).const_mul _),
    integral_const_mul]

theorem renewal_step (b : J → ℝ) : row R b ᵥ* L R S = row R (b ᵥ* gapStep R S) := by
  ext ⟨k,l⟩
  let H := jointStart R S (k,l)
  let F : Matrix (I×J) (I×J) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A => (row R b ᵥ* (A*B R (J := J))) (k,l)
      map_add' := by intro A C; rw [add_mul,vecMul_add]; rfl
      map_smul' := by intro r A; rw [smul_mul_assoc,vecMul_smul]; rfl }
  have hi := H.integrable_decay (s := 0) le_rfl 0
  have eq := F.integral_comp_comm hi.1
  change (∫ t in Ioi (0:ℝ), F (weighted (shifted H.generator 0) 0 t)) = F (kernelMoment (shifted H.generator 0) 0) at eq
  rw [H.kernel_moments (s := 0) le_rfl 0] at eq
  simp only [weighted,pow_zero,one_smul,shifted,zero_smul,sub_zero,Nat.factorial_zero,Nat.cast_one,zero_add,pow_one] at eq
  change _ = (row R b ᵥ* L R S) (k,l) at eq
  rw [← eq]
  change (∫ t in Ioi (0:ℝ), (row R b ᵥ* (exp (t • G R S) * B R (J := J))) (k,l)) =
    (R.initial k:ℝ)*(b ᵥ* gapStep R S) l
  rw [← expectation_row,← integral_const_mul,Representation.lifetime,integral_withDensity_eq_integral_toReal_smul
    R.density_continuous.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  rw [one_gap R S b ht.le,ENNReal.toReal_ofReal (R.density_nonneg ht.le)]
  rfl

theorem renewal_power (b : J → ℝ) (n : ℕ) :
    row R b ᵥ* (L R S)^n = row R (b ᵥ* (gapStep R S)^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,← vecMul_vecMul,← vecMul_vecMul,ih,renewal_step]

end LeanQueueingTheory.Markov.PhaseType.Deadline
