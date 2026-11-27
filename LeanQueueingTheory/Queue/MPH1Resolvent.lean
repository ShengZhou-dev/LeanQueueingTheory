import LeanQueueingTheory.Queue.MPH1AllLoads
import LeanQueueingTheory.Queue.PhaseClockRates

/-! # Nonnegative row recursion and its stable normalization -/
namespace LeanQueueingTheory.Queue.MPH1
open Matrix Markov Markov.PhaseType
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (S : Representation I) (a : ℝ≥0)

noncomputable def restarting : Representation I where
  initial := S.initial
  normalized := S.normalized
  generator := -A S a
  off_diag i j ne := by
    simp only [A,B,Matrix.neg_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,if_neg ne,mul_zero,add_zero,neg_sub,sub_neg_eq_add]
    exact add_nonneg (mul_nonneg a.coe_nonneg (S.initial j).coe_nonneg) (S.off_diag i j ne)
  row_sum i := by
    have norm : ∑ j,(S.initial j:ℝ)=1:=by exact_mod_cast S.normalized
    simp only [A,B,Matrix.neg_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,neg_add_rev,neg_sub,sub_neg_eq_add,restartRows,beta,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,
      Finset.sum_neg_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,←Finset.mul_sum,norm]
    linarith [S.row_sum i]
  nonsingular := (A_unit_all S a).neg

theorem A_inverse_nonneg (i j : I) : 0≤(A S a)⁻¹ i j := by
  simpa only [Representation.resolvent,shifted,NNReal.coe_zero,zero_smul,sub_zero,restarting,neg_neg]
    using (restarting S a).resolvent_nonneg 0 i j

theorem rate_nonneg (i j : I) : 0≤rate S a i j := mul_nonneg a.coe_nonneg (A_inverse_nonneg S a i j)

theorem resolvent_ones (stable : load S a<1) :
    (1-rate S a)⁻¹ *ᵥ ones=ones + ((a:ℝ)/(1-load S a)) • life S := by
  have u:=complement_unit S a stable
  have id:=mul_nonsing_inv _ ((1-rate S a).isUnit_iff_isUnit_det.mp u)
  rw [Matrix.sub_mul,one_mul,rate_resolvent S a stable] at id
  have eq : (1-rate S a)⁻¹=1+(a:ℝ) • (B S a)⁻¹:=eq_add_of_sub_eq id
  have bl:=congrArg ((B S a)⁻¹ *ᵥ ·) (B_life S a)
  rw [mulVec_mulVec,nonsing_inv_mul _ ((B S a).isUnit_iff_isUnit_det.mp (B_unit S a stable)),one_mulVec,mulVec_smul] at bl
  rw [eq,add_mulVec,one_mulVec,smul_mulVec,bl,smul_smul,div_mul_cancel₀ _ (sub_pos.mpr stable).ne']

theorem rate_series (stable : load S a<1) : HasSum (fun n : ℕ => rate S a^n) (1-rate S a)⁻¹ := by
  let R:=rate S a
  let w:=(1-R)⁻¹ *ᵥ ones
  have hw (i : I) : 1≤w i := by
    change 1≤((1-rate S a)⁻¹ *ᵥ ones) i
    rw [resolvent_ones S a stable]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg a.coe_nonneg (sub_pos.mpr stable).le) (life_positive S i).le)
  have drift : (1-R) *ᵥ w=ones := by
    rw [show (1-R) *ᵥ w=((1-R)*(1-R)⁻¹) *ᵥ ones from mulVec_mulVec ..,
      mul_nonsing_inv _ ((1-R).isUnit_iff_isUnit_det.mp (complement_unit S a stable)),one_mulVec]
  let M:=1+∑ j,w j
  have m1 : 1≤M:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => zero_le_one.trans (hw i)))
  have mp : 0<M:=zero_lt_one.trans_le m1
  let q:=1-1/M
  have q0 : 0≤q:=sub_nonneg.mpr ((div_le_one mp).mpr m1)
  have q1 : q<1:=sub_lt_self _ (one_div_pos.mpr mp)
  have bound (i : I) : (R *ᵥ w) i≤q*w i := by
    have eq:=congrFun drift i
    simp only [sub_mulVec,one_mulVec,Pi.sub_apply,ones] at eq
    have le : w i≤M:=(Finset.single_le_sum (fun j _ => zero_le_one.trans (hw j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
    dsimp only [q]; rw [sub_mul,one_mul,one_div,←div_eq_inv_mul]
    linarith [(div_le_one mp).mpr le]
  have sm : Summable (fun n : ℕ => R^n) := by
    apply Pi.summable.mpr; intro i; apply Pi.summable.mpr; intro j
    exact Summable.of_nonneg_of_le (fun n => Substochastic.power_nonneg R (rate_nonneg S a) n i j)
      (fun n => Substochastic.power_bound R (rate_nonneg S a) w q0 hw bound n i j)
      ((summable_geometric_of_lt_one q0 q1).mul_right _)
  have eq:=congrArg (·*(1-R)⁻¹) sm.tsum_pow_mul_one_sub
  rw [mul_assoc,mul_nonsing_inv _ ((1-R).isUnit_iff_isUnit_det.mp (complement_unit S a stable)),mul_one,one_mul] at eq
  exact eq ▸ sm.hasSum

end LeanQueueingTheory.Queue.MPH1
