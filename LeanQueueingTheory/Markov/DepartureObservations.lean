import LeanQueueingTheory.Markov.DepartureKernel
import LeanQueueingTheory.Markov.MarkedEpochs

/-! # Stationary phase flux at upward and downward QBD transitions -/
namespace LeanQueueingTheory.Markov.MarkedExcursions
open MarkedEpochs
open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The selected part of a uniformized step. Its rate is the corresponding
generator block divided by the common clock speed. -/
def leftStep (D₁ : I → J → ℝ≥0∞) (D : I → I → ℝ≥0∞) : Block (Population J I)
  | .inr (0,i), .inl j => D₁ i j
  | .inr (n+1,i), .inr (k,j) => if n=k then D i j else 0
  | _, _ => 0

def rightStep (B₀ : J → I → ℝ≥0∞) (B : I → I → ℝ≥0∞) : Block (Population J I)
  | .inl i, .inr (0,j) => B₀ i j
  | .inr (n,i), .inr (k+1,j) => if n=k then B i j else 0
  | _, _ => 0

theorem down_flux (p : Row (Population J I)) (D₁ : I → J → ℝ≥0∞) (D : I → I → ℝ≥0∞) :
    (∀ j,act p (leftStep D₁ D) (.inl j)=∑ i,p (.inr (0,i))*D₁ i j) ∧
    ∀ k j,act p (leftStep D₁ D) (.inr (k,j))=∑ i,p (.inr (k+1,i))*D i j := by
  constructor
  · intro j
    unfold act
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,ENNReal.tsum_prod',tsum_eq_zero_add' ENNReal.summable]
    simp [leftStep,tsum_fintype]
  · intro k j
    unfold act
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,ENNReal.tsum_prod',tsum_eq_zero_add' ENNReal.summable]
    simp only [leftStep,mul_zero,zero_add,tsum_fintype,Finset.sum_const_zero]
    rw [tsum_eq_single k]
    · simp
    · intro n hn; simp [hn]

theorem up_flux (p : Row (Population J I)) (B₀ : J → I → ℝ≥0∞) (B : I → I → ℝ≥0∞) :
    (∀ j,act p (rightStep B₀ B) (.inr (0,j))=∑ i,p (.inl i)*B₀ i j) ∧
    ∀ k j,act p (rightStep B₀ B) (.inr (k+1,j))=∑ i,p (.inr (k,i))*B i j := by
  constructor
  · intro j
    unfold act; rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,ENNReal.tsum_prod']; simp [rightStep,tsum_fintype]
  · intro k j
    unfold act; rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,ENNReal.tsum_prod']
    simp only [rightStep,mul_zero,zero_add,tsum_fintype,Finset.sum_const_zero]
    rw [tsum_eq_single k]
    · simp
    · intro n hn; simp [hn]

namespace BoundaryLaws
variable [DecidableEq I] {U V : KernelBlock I I} {D : KernelBlock I J} {H : KernelBlock J I}
  (L : BoundaryLaws U V D H)

theorem zero_to_zero (i j : J) : L.departure (.inl i) (.inl j)=ENNReal.ofReal ((H*D) i j) := by
  change ((L.entrance i).bind L.oneRow) _=_
  rw [PMF.bind_apply,tsum_fintype]
  change ∑ k, ENNReal.ofReal (H i k)*ENNReal.ofReal (D k j)=_
  simp_rw [←ENNReal.ofReal_mul (L.empty i _)]
  exact (ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (L.empty i k) (L.last k j))).symm

theorem zero_to_positive (i : J) (n : ℕ) (j : I) : L.departure (.inl i) (.inr (n,j))=
    ENNReal.ofReal ((H*(U^(n+1)*V)) i j) := by
  change ((L.entrance i).bind L.oneRow) _=_
  rw [PMF.bind_apply,tsum_fintype]
  change ∑ k,ENNReal.ofReal (H i k)*ENNReal.ofReal ((U^(n+1)*V) k j)=_
  simp_rw [←ENNReal.ofReal_mul (L.empty i _)]
  exact (ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (L.empty i k) (L.term_nonneg _ k j))).symm

theorem one_to_zero (i : I) (j : J) : L.departure (.inr (0,i)) (.inl j)=ENNReal.ofReal (D i j) := rfl
theorem one_to_positive (i j : I) (k : ℕ) :
    L.departure (.inr (0,i)) (.inr (k,j))=ENNReal.ofReal ((U^(k+1)*V) i j) := rfl

theorem bulk_probability (i j : I) (n k : ℕ) :
    L.departure (.inr (n+1,i)) (.inr (n+k,j))=ENNReal.ofReal ((U^k*V) i j) := by
  change ((L.bulkRow i).map (fun p => Sum.inr (α := J) (n+p.1,p.2))) _=_
  rw [PMF.map_apply,tsum_eq_single (k,j)]
  · rw [if_pos rfl]; rfl
  · rintro ⟨a,b⟩ ne
    apply if_neg
    intro h
    apply ne
    injection Sum.inr.inj h with h₁ h₂
    exact Prod.ext (Nat.add_left_cancel h₁).symm h₂.symm

end BoundaryLaws

/-- One phase suffices to distinguish the boundary up rate from the bulk
rate in the one-up-before-down probability of (7.4.3). -/
theorem boundary_up_counterexample :
    ((1/3:ℝ)*1)*((1/3)*2)=2/9 ∧ ((1/3:ℝ)*4)*((1/3)*2)=8/9 ∧ (2/9:ℝ)≠8/9 := by norm_num

end LeanQueueingTheory.Markov.MarkedExcursions
