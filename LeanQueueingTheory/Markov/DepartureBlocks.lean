import LeanQueueingTheory.Markov.ExcursionBlocks

/-! # QBD departure rows at zero, one and homogeneous positive levels -/
namespace LeanQueueingTheory.Markov.MarkedExcursions
open Matrix
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
variable (U V : KernelBlock I I) (D : KernelBlock I J) (H : KernelBlock J I)

/-- U is a first upwards exit, V the ordinary down exit. D is a down exit
from level one and H is the exit from zero, which is always upwards. -/
structure BoundaryLaws : Prop where
  up : ∀ i j,0≤U i j
  down : ∀ i j,0≤V i j
  last : ∀ i j,0≤D i j
  empty : ∀ i j,0≤H i j
  choices : total U+total V=fun _ => 1
  boundary : total D=total V
  enter : total H=fun _ => 1
  proper : IsUnit ((1:KernelBlock I I)-U)

namespace BoundaryLaws
variable {U V D H} (L : BoundaryLaws U V D H)
include L

theorem powers : Summable fun n : ℕ => U^n := by
  apply Substochastic.summable_powers U L.up _ L.proper
  intro i
  have e:=congrFun L.choices i
  rw [Pi.add_apply,total_apply,total_apply] at e
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => L.down i j)]

/-- The number of up-moves preceding the next down-move has total
probability one. Properness only concerns the finite up-exit matrix. -/
theorem all_exits (i : I) : HasSum (fun n : ℕ => total (U^n*V) i) 1 := by
  have row : total V=(1-U) *ᵥ (fun _ => 1) := by
    rw [sub_mulVec,one_mulVec]; ext k
    have e:=congrFun L.choices k
    change total U k+total V k=1 at e
    change total V k=1-total U k
    linarith
  have e (j : I):=(Pi.hasSum.mp (Pi.hasSum.mp L.powers.hasSum i) j).mul_right (total V j)
  have s:=hasSum_sum (s := Finset.univ) (fun j _ => e j)
  have one : (∑' n : ℕ,U^n) *ᵥ total V=fun _ => 1 := by rw [row,mulVec_mulVec,L.powers.tsum_pow_mul_one_sub,one_mulVec]
  simp only [total_mul]
  exact (congrFun one i) ▸ s

theorem term_nonneg (n : ℕ) (i j : I) : 0≤(U^n*V) i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Substochastic.power_nonneg U L.up n i k) (L.down k j)

/-- The first row entering level zero uses D in place of V. All positive
destinations retain their actual terminal phases. -/
theorem level_one (i : I) : total D i+(∑' n : ℕ,total (U^(n+1)*V) i)=1 := by
  have h:=L.all_exits i
  have e:=h.summable.sum_add_tsum_nat_add 1
  simpa only [Finset.sum_range_one,pow_zero,one_mul,h.tsum_eq,L.boundary] using e

theorem empty_exit (i : J) : total (H*D) i+(∑' n : ℕ,total (H*(U^(n+1)*V)) i)=1 := by
  have sum (k : I) : Summable fun n : ℕ => total (U^(n+1)*V) k :=
    (summable_nat_add_iff 1).mpr (L.all_exits k).summable
  have series:=hasSum_sum (s := Finset.univ) (fun k _ => (sum k).hasSum.mul_left (H i k))
  have e : (∑' n : ℕ,total (H*(U^(n+1)*V)) i)=∑ k,H i k*(∑' n : ℕ,total (U^(n+1)*V) k) := by
    simp only [total_mul H]; exact series.tsum_eq
  rw [e,total_mul]
  change (∑ k,H i k*total D k)+_=_
  rw [←Finset.sum_add_distrib]
  simp_rw [←mul_add,L.level_one,mul_one]
  exact (total_apply H i).symm.trans (congrFun L.enter i)

end BoundaryLaws
end LeanQueueingTheory.Markov.MarkedExcursions
