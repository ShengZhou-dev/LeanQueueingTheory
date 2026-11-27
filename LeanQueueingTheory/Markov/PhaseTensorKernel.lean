import LeanQueueingTheory.Markov.PhaseLyapunov
import LeanQueueingTheory.Markov.PhasePoissonCount
import LeanQueueingTheory.Markov.PhaseExtrema

/-! # Running a finite phase process against a PH deadline -/
namespace LeanQueueingTheory.Markov.PhaseType
open Matrix NormedSpace MeasureTheory Set
open scoped Kronecker NNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def fromPhase (G : Matrix I I ℝ) (off : ∀ i j, i≠j → 0 ≤ G i j)
    (row : ∀ i, ∑ j, G i j ≤ 0) (hu : IsUnit G) (p : I) : Representation I where
  initial i := if i=p then 1 else 0
  normalized := by simp
  generator := G
  off_diag := off
  row_sum := row
  nonsingular := hu

noncomputable def sumGenerator (T : Matrix I I ℝ) (S : Matrix J J ℝ) :=
  T ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix I I ℝ) ⊗ₖ S

omit [Fintype I] [Fintype J] in
theorem sumGenerator_off {T : Matrix I I ℝ} {S : Matrix J J ℝ}
    (ht : ∀ i k, i≠k → 0 ≤ T i k) (hs : ∀ j l, j≠l → 0 ≤ S j l)
    (p q : I×J) (h : p ≠ q) : 0 ≤ sumGenerator T S p q := by
  rcases p with ⟨i,j⟩; rcases q with ⟨k,l⟩
  by_cases a : i=k <;> by_cases b : j=l
  · exact (h (Prod.ext a b)).elim
  · simpa [sumGenerator,kronecker_apply,Matrix.one_apply,a,b] using hs j l b
  · simpa [sumGenerator,kronecker_apply,Matrix.one_apply,a,b] using ht i k a
  · simp [sumGenerator,a,b]

omit [DecidableEq I] [DecidableEq J] in
theorem tensor_action (A : Matrix I I ℝ) (B : Matrix J J ℝ) (x : I → ℝ) (y : J → ℝ)
    (i : I) (j : J) : ((A ⊗ₖ B) *ᵥ (fun p => x p.1*y p.2)) (i,j) =
      (A *ᵥ x) i * (B *ᵥ y) j := by
  change (∑ p : I×J, (A i p.1 * B j p.2)*(x p.1*y p.2)) = _
  rw [Fintype.sum_prod_type]
  unfold mulVec dotProduct
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem sumGenerator_action (T : Matrix I I ℝ) (S : Matrix J J ℝ) (x : I → ℝ) (y : J → ℝ)
    (i : I) (j : J) : (sumGenerator T S *ᵥ (fun p => x p.1*y p.2)) (i,j) =
      (T *ᵥ x) i*y j + x i*(S *ᵥ y) j := by
  rw [sumGenerator,add_mulVec,Pi.add_apply,tensor_action,tensor_action,one_mulVec,one_mulVec]

theorem sumGenerator_row (T : Matrix I I ℝ) (S : Matrix J J ℝ) (i : I) (j : J) :
    (∑ q, sumGenerator T S (i,j) q) = (∑ k, T i k) + ∑ l, S j l := by
  simpa only [mulVec,dotProduct,mul_one,one_mul] using sumGenerator_action T S (fun _ => 1) (fun _ => 1) i j

theorem sumGenerator_unit (T : Matrix I I ℝ) (ht : ∀ i j, i≠j → 0 ≤ T i j)
    (hr : ∀ i, ∑ j, T i j ≤ 0) (S : Representation J) : IsUnit (sumGenerator T S.generator) := by
  obtain ⟨w,hw,hd⟩ := drift_weight _ S.row_sum S.nonsingular
  apply unit_of_drift _ (sumGenerator_off ht S.off_diag) (fun p => w p.2) (fun p => hw p.2)
  rintro ⟨i,j⟩
  have h := sumGenerator_action T S.generator (fun _ => 1) w i j
  simp only [one_mul] at h
  rw [h]
  have hn : (T *ᵥ (fun _ => (1:ℝ))) i ≤ 0 := by simpa [mulVec,dotProduct] using hr i
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hn (hw j).le) (hd j)

noncomputable def expBlock (G : Matrix I I ℝ) : TransientBlock I where
  G := G
  B t := exp (t • G)
  initial := by simp
  compose s t _ _ := by
    rw [add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl G).smul_left s).smul_right t)]
  continuous := (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) G t).continuousAt).continuousOn
  generator := by simpa using (hasDerivAt_exp_smul_const (𝕂 := ℝ) G 0).hasDerivWithinAt (s := Ici 0)

theorem exp_sumGenerator (T : Matrix I I ℝ) (S : Matrix J J ℝ) {t : ℝ} (ht : 0 ≤ t) :
    exp (t • sumGenerator T S) = exp (t • T) ⊗ₖ exp (t • S) :=
  ((TransientBlock.tensor (expBlock T) (expBlock S)).exponential ht).symm

end LeanQueueingTheory.Markov.PhaseType
