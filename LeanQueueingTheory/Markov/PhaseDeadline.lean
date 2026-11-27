import LeanQueueingTheory.Markov.PhaseTensorKernel
import LeanQueueingTheory.Markov.MarkedExcursions

/-! # The discrete PH candidate for renewals before a PH deadline -/
namespace LeanQueueingTheory.Markov.PhaseType.Deadline
open Matrix NormedSpace MeasureTheory Set
open scoped Kronecker NNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (R : Representation I) (S : Representation J)

noncomputable def G := sumGenerator R.generator S.generator
noncomputable def B := R.restart ⊗ₖ (1 : Matrix J J ℝ)
noncomputable def U := (-(G R S))⁻¹
noncomputable def L := U R S * B R (J := J)
noncomputable def start (p : I×J) := (R.initial p.1:ℝ)*(S.initial p.2:ℝ)

theorem G_unit : IsUnit (G R S) := sumGenerator_unit _ R.off_diag R.row_sum S

theorem G_row (p : I×J) : ∑ q, G R S p q ≤ 0 := by
  rcases p with ⟨i,j⟩
  exact (sumGenerator_row ..).trans_le (add_nonpos (R.row_sum i) (S.row_sum j))

noncomputable def jointStart (p : I×J) := fromPhase (G R S) (sumGenerator_off R.off_diag S.off_diag)
  (G_row R S) (G_unit R S) p

theorem U_nonneg (p q : I×J) : 0 ≤ U R S p q := by
  simpa only [Representation.resolvent,shifted,NNReal.coe_zero,zero_smul,sub_zero,jointStart,fromPhase,U]
    using (jointStart R S p).resolvent_nonneg 0 p q

omit [Fintype J] in
theorem B_nonneg (p q : I×J) : 0 ≤ B R (J := J) p q := by
  change 0 ≤ (R.exitRate p.1*(R.initial q.1:ℝ))*((1:Matrix J J ℝ) p.2 q.2)
  apply mul_nonneg (mul_nonneg (R.exitRate_nonneg _) (R.initial _).coe_nonneg)
  simp only [Matrix.one_apply]; positivity

theorem L_nonneg (p q : I×J) : 0 ≤ L R S p q :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (U_nonneg R S p k) (B_nonneg R k q))

theorem renewed : G R S + B R (J := J) = sumGenerator R.renewalGenerator S.generator := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (R.generator i k*(1:Matrix J J ℝ) j l + (1:Matrix I I ℝ) i k*S.generator j l) +
    R.restart i k*(1:Matrix J J ℝ) j l = (R.generator i k+R.restart i k)*(1:Matrix J J ℝ) j l +
    (1:Matrix I I ℝ) i k*S.generator j l
  ring

theorem complement : 1-L R S = U R S*(-sumGenerator R.renewalGenerator S.generator) := by
  have inv := nonsing_inv_mul (-(G R S)) ((-(G R S)).isUnit_iff_isUnit_det.mp (G_unit R S).neg)
  change U R S*(-G R S) = 1 at inv
  rw [←renewed,neg_add,Matrix.mul_add,inv,Matrix.mul_neg,← sub_eq_add_neg]
  rfl

theorem L_unit : IsUnit (1-L R S) := by
  rw [complement]
  exact (Matrix.isUnit_nonsing_inv_iff.mpr (G_unit R S).neg).mul
    (sumGenerator_unit _ R.renewalGenerator_off_diag (fun i => (R.renewalGenerator_row i).le) S).neg

theorem exit_vector : (1-L R S) *ᵥ (fun _ => (1:ℝ)) = U R S *ᵥ (fun p => S.exitRate p.2) := by
  rw [complement,← mulVec_mulVec]
  congr 1
  ext ⟨i,j⟩
  simp only [mulVec,dotProduct,mul_one,Matrix.neg_apply,Finset.sum_neg_distrib,sumGenerator_row,R.renewalGenerator_row,zero_add,Representation.exitRate]

theorem L_row (p : I×J) : ∑ q, L R S p q ≤ 1 := by
  have h := exit_vector R S
  rw [sub_mulVec,one_mulVec] at h
  have he := congrFun h p
  have nn : 0 ≤ (U R S *ᵥ (fun q => S.exitRate q.2)) p :=
    Finset.sum_nonneg (fun q _ => mul_nonneg (U_nonneg R S p q) (S.exitRate_nonneg q.2))
  rw [←he] at nn
  simpa [mulVec,dotProduct] using nn

theorem start_sum : ∑ p, start R S p = 1 := by
  have a : ∑ i, (R.initial i:ℝ) = 1 := by exact_mod_cast R.normalized
  have b : ∑ j, (S.initial j:ℝ) = 1 := by exact_mod_cast S.normalized
  simp [start,Fintype.sum_prod_type,← Finset.mul_sum,b,a]

noncomputable def countModel : DiscretePH (I×J) where
  step := L R S
  nonneg := L_nonneg R S
  row_le := L_row R S
  proper := L_unit R S
  initial := start R S ᵥ* L R S
  initial_nonneg q := Finset.sum_nonneg (fun p _ => mul_nonneg
    (mul_nonneg (R.initial _).coe_nonneg (S.initial _).coe_nonneg) (L_nonneg R S p q))
  subprob := by
    simp only [vecMul,dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [←start_sum R S]
    exact Finset.sum_le_sum (fun p _ => mul_le_of_le_one_right
      (mul_nonneg (R.initial _).coe_nonneg (S.initial _).coe_nonneg) (L_row R S p))

theorem count_atom : (countModel R S).atom = start R S ⬝ᵥ (U R S *ᵥ (fun p => S.exitRate p.2)) := by
  rw [←exit_vector,sub_mulVec,one_mulVec,dotProduct_sub,dotProduct_mulVec]
  change 1 - ∑ q, (start R S ᵥ* L R S) q = _
  simp [dotProduct,start_sum]

end LeanQueueingTheory.Markov.PhaseType.Deadline
