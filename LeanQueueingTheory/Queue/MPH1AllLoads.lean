import LeanQueueingTheory.Queue.MPH1Rate

/-! # Invertibility of the M/PH/1 finite-buffer recursion at every load -/
namespace LeanQueueingTheory.Queue.MPH1
open Markov Markov.PhaseType Matrix MeasureTheory
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (S : Representation I) (a : ℝ≥0)

theorem transform_positive : 0<beta S ⬝ᵥ (S.resolvent a *ᵥ S.exitRate) := by
  change 0<S.transferValue (S.transfer a)
  rw [←S.lifetime_transform a.coe_nonneg]
  have integ : Integrable (fun t : ℝ => Real.exp (-(a:ℝ)*t)) S.lifetime := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [S.lifetime_supported] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.coe_nonneg) ht)
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) integ]
  simp [Function.support,Real.exp_ne_zero]

theorem A_unit_all : IsUnit (A S a) := by
  let D:= -(shifted S.generator a)
  have repr : A S a=D-(a:ℝ) • restartRows S := by
    unfold A B D shifted; abel
  have atOne:=congrArg (beta S ⬝ᵥ ·) (S.count_exit a)
  rw [sub_mulVec,one_mulVec,dotProduct_sub,beta_one,Representation.countStep,smul_mulVec,dotProduct_smul,
    smul_eq_mul] at atOne
  have strict : (a:ℝ)*(beta S ⬝ᵥ (S.resolvent a *ᵥ ones))<1 := by linarith [transform_positive S a]
  have ker (x : I → ℝ) (hx : A S a *ᵥ x=0) : x=0 := by
    rw [repr,sub_mulVec,sub_eq_zero] at hx
    have eq:=congrArg (S.resolvent a *ᵥ ·) hx
    rw [mulVec_mulVec,show S.resolvent a*D=1 from nonsing_inv_mul _ (D.isUnit_iff_isUnit_det.mp
      (S.resolvent_unit a.coe_nonneg)),one_mulVec,smul_mulVec] at eq
    have beta_x : restartRows S *ᵥ x=(beta S ⬝ᵥ x) • ones := by ext i; simp only [Pi.smul_apply,ones,smul_eq_mul,mul_one]; rfl
    rw [beta_x,smul_smul,mulVec_smul] at eq
    have scalar:=congrArg (beta S ⬝ᵥ ·) eq
    rw [dotProduct_smul,smul_eq_mul] at scalar
    have cancel : (beta S ⬝ᵥ x)*(1-(a:ℝ)*(beta S ⬝ᵥ (S.resolvent a *ᵥ ones)))=0 := by linarith only [scalar]
    rw [(mul_eq_zero.mp cancel).resolve_right (sub_pos.mpr strict).ne',mul_zero,zero_smul] at eq
    exact eq
  apply Matrix.mulVec_injective_iff_isUnit.mp
  exact fun x y h => sub_eq_zero.mp (ker (x-y) (by rw [mulVec_sub,h,sub_self]))

theorem rate_exit : rate S a *ᵥ S.exitRate=(a:ℝ) • ones := by
  rw [rate,smul_mulVec,←A_one S a,mulVec_mulVec,
    nonsing_inv_mul _ ((A S a).isUnit_iff_isUnit_det.mp (A_unit_all S a)),one_mulVec]

/-- A phase row y at the next occupied level is recovered from the row x
below whenever local flux and phase balance give y A = a x. -/
theorem solve_row (x y : I → ℝ) (balance : y ᵥ* A S a=(a:ℝ) • x) : y=x ᵥ* rate S a := by
  have h:=congrArg (· ᵥ* (A S a)⁻¹) balance
  rwa [vecMul_vecMul,mul_nonsing_inv _ ((A S a).isUnit_iff_isUnit_det.mp (A_unit_all S a)),
    vecMul_one,smul_vecMul,←vecMul_smul] at h

end LeanQueueingTheory.Queue.MPH1
