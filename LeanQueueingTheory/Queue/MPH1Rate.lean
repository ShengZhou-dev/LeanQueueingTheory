import LeanQueueingTheory.Markov.PhaseLyapunov
import LeanQueueingTheory.Markov.PhasePoissonCount

/-! # The explicit M/PH/1 rate matrix and its departure normalization -/
namespace LeanQueueingTheory.Queue.MPH1
open Matrix Markov Markov.PhaseType
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (S : Representation I) (a : ℝ≥0)

noncomputable abbrev beta (i : I) : ℝ := S.initial i
abbrev ones : I → ℝ := fun _ => 1
noncomputable def life := (-S.generator)⁻¹ *ᵥ (ones : I → ℝ)
noncomputable def load := (a:ℝ)*(beta S ⬝ᵥ life S)
noncomputable def restartRows : Matrix I I ℝ := fun _ j => beta S j
noncomputable def B := -S.generator - (a:ℝ) • restartRows S
noncomputable def A := B S a + (a:ℝ) • (1 : Matrix I I ℝ)
noncomputable def rate := (a:ℝ) • (A S a)⁻¹

theorem beta_one : beta S ⬝ᵥ ones = 1 := by
  simp only [dotProduct,ones,mul_one]
  exact_mod_cast S.normalized

theorem generator_life : (-S.generator) *ᵥ life S = ones := by
  rw [life,mulVec_mulVec,mul_nonsing_inv _ ((-S.generator).isUnit_iff_isUnit_det.mp S.nonsingular.neg),one_mulVec]

theorem life_positive (i : I) : 0 < life S i := by
  have nn (i) : 0 ≤ life S i := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg _ zero_le_one
    simpa only [Representation.resolvent,shifted,NNReal.coe_zero,zero_smul,sub_zero] using S.resolvent_nonneg 0 i j
  apply lt_of_le_of_ne (nn i)
  intro eq
  have h := congrFun (generator_life S) i
  have ne : (∑ j, (-S.generator i j)*life S j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    by_cases e : i=j
    · subst j; rw [←eq,mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (S.off_diag i j e)) (nn _)
  change (∑ j, (-S.generator i j)*life S j)=1 at h
  linarith

theorem B_life : B S a *ᵥ life S = (1-load S a) • ones := by
  rw [B,sub_mulVec,generator_life,smul_mulVec]
  ext i
  change 1-(a:ℝ)*(beta S ⬝ᵥ life S) = _*1
  rw [mul_one]
  rfl

private theorem B_off (i j : I) (ne : i≠j) : 0 ≤ (-B S a) i j := by
  simp only [B,Matrix.neg_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,neg_sub,sub_neg_eq_add]
  exact add_nonneg (mul_nonneg a.coe_nonneg (S.initial j).coe_nonneg) (S.off_diag i j ne)

theorem B_unit (stable : load S a < 1) : IsUnit (B S a) := by
  have h := unit_of_drift (-B S a) (B_off S a) (life S) (life_positive S) (fun i => by
    rw [neg_mulVec,B_life]; change -((1-load S a)*1)<0; linarith)
  simpa only [neg_neg] using h.neg

theorem A_unit (stable : load S a < 1) : IsUnit (A S a) := by
  have off (i j : I) (ne : i ≠ j) : 0 ≤ (-A S a) i j := by
    simpa [A,Matrix.one_apply,ne] using B_off S a i j ne
  have h := unit_of_drift (-A S a) off (life S) (life_positive S) (fun i => by
    rw [neg_mulVec,A,add_mulVec,B_life,smul_mulVec,one_mulVec]
    change -((1-load S a)*1+(a:ℝ)*life S i)<0
    linarith [mul_nonneg a.coe_nonneg (life_positive S i).le])
  simpa only [neg_neg] using h.neg

theorem complement (stable : load S a < 1) : 1-rate S a = (A S a)⁻¹*B S a := by
  have inv := nonsing_inv_mul _ ((A S a).isUnit_iff_isUnit_det.mp (A_unit S a stable))
  conv at inv => lhs; rhs; rw [A]
  rw [Matrix.mul_add,Matrix.mul_smul,mul_one] at inv
  change 1-(a:ℝ) • (A S a)⁻¹ = _
  rw [←inv,add_sub_cancel_right]

theorem complement_unit (stable : load S a < 1) : IsUnit (1-rate S a) := by
  rw [complement S a stable]
  exact (Matrix.isUnit_nonsing_inv_iff.mpr (A_unit S a stable)).mul (B_unit S a stable)

theorem A_one : A S a *ᵥ ones = S.exitRate := by
  rw [A,B,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  ext i
  change (-S.generator *ᵥ ones) i-(a:ℝ)*(beta S ⬝ᵥ ones)+(a:ℝ)*1=S.exitRate i
  rw [beta_one]
  simp [mulVec,dotProduct,ones,Representation.exitRate]

theorem B_exit : B S a *ᵥ ones = S.exitRate-(a:ℝ) • ones := by
  rw [←A_one S a,A,add_mulVec,smul_mulVec,one_mulVec,add_sub_cancel_right]

theorem B_inverse_rhs (stable : load S a < 1) :
    (B S a)⁻¹ *ᵥ S.exitRate = ones + ((a:ℝ)/(1-load S a)) • life S := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr (B_unit S a stable)
  rw [mulVec_mulVec,mul_nonsing_inv _ ((B S a).isUnit_iff_isUnit_det.mp (B_unit S a stable)),one_mulVec,
    mulVec_add,B_exit,mulVec_smul,B_life,smul_smul,div_mul_cancel₀ _ (sub_pos.mpr stable).ne',sub_add_cancel]

theorem rate_resolvent (stable : load S a < 1) :
    rate S a*(1-rate S a)⁻¹ = (a:ℝ) • (B S a)⁻¹ := by
  have eq : (1-rate S a)*(A S a) = B S a := by
    rw [Matrix.sub_mul,one_mul,rate,Matrix.smul_mul,nonsing_inv_mul _ ((A S a).isUnit_iff_isUnit_det.mp (A_unit S a stable)),A]
    abel
  calc
    _ = (a:ℝ) • ((A S a)⁻¹*(1-rate S a)⁻¹) := Matrix.smul_mul _ _ _
    _ = _ := by rw [←Matrix.mul_inv_rev,eq]

theorem departure_intensity (stable : load S a < 1) :
    (1-load S a)*(beta S ⬝ᵥ ((rate S a*(1-rate S a)⁻¹) *ᵥ S.exitRate)) = a := by
  rw [rate_resolvent S a stable,smul_mulVec,B_inverse_rhs S a stable,dotProduct_smul,dotProduct_add,
    dotProduct_smul,beta_one,smul_eq_mul,smul_eq_mul]
  field_simp [(sub_pos.mpr stable).ne']
  unfold load
  ring

end LeanQueueingTheory.Queue.MPH1
