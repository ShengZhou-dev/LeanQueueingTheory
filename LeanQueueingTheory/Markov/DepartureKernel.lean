import LeanQueueingTheory.Markov.DepartureBlocks
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Stochastic departure kernel with a separate level-zero phase space -/
namespace LeanQueueingTheory.Markov.MarkedExcursions
open Matrix
open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {U V : KernelBlock I I} {D : KernelBlock I J} {H : KernelBlock J I}
abbrev Population (J I : Type*) := Sum J (ℕ × I)

/-- Construct the three first-direction matrices directly from silent,
up and down clock marks. The first down-step from level one can end in
a different phase space. -/
theorem boundary_of_steps (S A B : KernelBlock I I) (D₁ : KernelBlock I J)
    (S₀ : KernelBlock J J) (B₀ : KernelBlock J I)
    (s : Summable fun n : ℕ => S^n) (s₀ : Summable fun n : ℕ => S₀^n)
    (ns : ∀ i j,0≤S i j) (na : ∀ i j,0≤A i j) (nb : ∀ i j,0≤B i j) (nd : ∀ i j,0≤D₁ i j)
    (nz : ∀ i j,0≤S₀ i j) (ne : ∀ i j,0≤B₀ i j)
    (bulk : total A+total B=(fun _ => 1)-total S)
    (one : total D₁=total B) (zero : total B₀=(fun _ => 1)-total S₀)
    (proper : IsUnit ((1:KernelBlock I I)-first S A)) :
    BoundaryLaws (first S A) (first S B) (first S D₁) (first S₀ B₀) := by
  have eq : total B₀+total (0:KernelBlock J I)=(fun _ => 1)-total S₀ := by simpa [total] using zero
  refine ⟨first_nonneg _ _ ns na,first_nonneg _ _ ns nb,first_nonneg _ _ ns nd,first_nonneg _ _ nz ne,
    first_total S A B s bulk,?_,?_,proper⟩
  · rw [first_eq _ _ s,first_eq _ _ s,total_mul,total_mul,one]
  · have h:=first_total S₀ B₀ (0:KernelBlock J I) s₀ eq
    simpa only [first_eq _ _ s₀,Matrix.mul_zero,total,zero_mulVec,add_zero] using h

namespace BoundaryLaws
variable (L : BoundaryLaws U V D H)
include L
omit [DecidableEq J] in
theorem bulk_mass (i : I) : ∑' p : ℕ × I,ENNReal.ofReal ((U^p.1*V) i p.2)=1 := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun k _ => L.term_nonneg _ i k),←total_apply]
  rw [←ENNReal.ofReal_tsum_of_nonneg _ (L.all_exits i).summable,(L.all_exits i).tsum_eq,ENNReal.ofReal_one]
  intro n; rw [total_apply]; exact Finset.sum_nonneg fun k _ => L.term_nonneg n i k

noncomputable def bulkRow (i : I) : PMF (ℕ × I) :=
  ⟨fun p => ENNReal.ofReal ((U^p.1*V) i p.2),ENNReal.summable.hasSum_iff.mpr (L.bulk_mass i)⟩

private noncomputable def atOne (i : I) : Population J I → ℝ≥0∞ :=
  Sum.elim (fun j => ENNReal.ofReal (D i j)) (fun p => ENNReal.ofReal ((U^(p.1+1)*V) i p.2))

omit [DecidableEq J] in
private theorem one_mass (i : I) : ∑' x,atOne (U := U) (V := V) (D := D) i x=1 := by
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,tsum_fintype,ENNReal.tsum_prod']
  simp only [atOne,Sum.elim_inl,Sum.elim_inr,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun k _ => L.last i k),
    ←ENNReal.ofReal_sum_of_nonneg (fun k _ => L.term_nonneg _ i k),←total_apply]
  have s := (summable_nat_add_iff 1).mpr (L.all_exits i).summable
  have nn (n : ℕ) : 0≤total (U^n*V) i := by rw [total_apply]; exact Finset.sum_nonneg fun j _ => L.term_nonneg n i j
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => nn (n+1)) s,←ENNReal.ofReal_add (by
    rw [total_apply]; exact Finset.sum_nonneg (fun j _ => L.last i j)) (tsum_nonneg (fun n => nn (n+1))),
    L.level_one,ENNReal.ofReal_one]

noncomputable def oneRow (i : I) : PMF (Population J I) := ⟨atOne (U := U) (V := V) (D := D) i,ENNReal.summable.hasSum_iff.mpr (L.one_mass i)⟩

noncomputable def entrance (i : J) : PMF I :=
  PMF.ofFintype (fun j => ENNReal.ofReal (H i j)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => L.empty i j),←total_apply, L.enter,ENNReal.ofReal_one])

/-- Row zero first enters level one. At positive levels beyond one the
first down-move ends one level lower, plus all intervening up-moves. -/
noncomputable def departure : Population J I → PMF (Population J I)
  | .inl j => (L.entrance j).bind L.oneRow
  | .inr (0,i) => L.oneRow i
  | .inr (n+1,i) => (L.bulkRow i).map (fun p => .inr (n+p.1,p.2))

end BoundaryLaws
end LeanQueueingTheory.Markov.MarkedExcursions
