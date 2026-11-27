import LeanQueueingTheory.Markov.BlockClockDrift
import LeanQueueingTheory.Markov.GeometricDrift

/-! # Nearest-neighbor queues with population-dependent acceptance and service

Every level has the same phase space. Setting the upward block to zero at
capacity implements a finite queue in a countable state space. The
diagonal block records rejected arrivals that change the phase. -/
namespace LeanQueueingTheory.Markov
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
structure LevelClock (I : Type*) [Fintype I] where
  speed : ℝ≥0
  positive : 0<speed
  up : ℕ → Matrix I I ℝ≥0
  stay : ℕ → Matrix I I ℝ≥0
  down : ℕ → Matrix I I ℝ≥0
  zero_down : down 0=0
  total : ∀ n i,(∑ j,up n i j)+(∑ j,stay n i j)+(∑ j,down n i j)=speed

namespace LevelClock
variable {I : Type*} [Fintype I] (C : LevelClock I)
noncomputable def clock : BoundedEvents (ℕ×I) (Fin 3×I) where
  speed := C.speed
  positive := C.positive
  rate x l := ![C.up x.1,C.stay x.1,C.down x.1] l.1 x.2 l.2
  move x l := (![x.1+1,x.1,x.1-1] l.1,l.2)
  bound x := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_three]
    exact (C.total x.1 x.2).le

noncomputable def asReal (M : Matrix I I ℝ≥0) : Matrix I I ℝ := fun i j => M i j

variable [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I]

theorem scaled (n m : ℕ) (i j : I) :
    (C.clock.kernel (n,i)).real {(m,j)}*(C.speed:ℝ)=
      (if n+1=m then (C.up n i j:ℝ) else 0)+(if n=m then (C.stay n i j:ℝ) else 0)+
      (if n=m+1 then (C.down n i j:ℝ) else 0) := by
  classical
  have h:=congrArg ENNReal.toReal (C.clock.scaled_row (n,i) (m,j))
  have idle : C.clock.idle (n,i)=0 := by
    apply tsub_eq_zero_of_le
    rw [Fintype.sum_prod_type,Fin.sum_univ_three]; exact (C.total n i).ge
  rw [idle,ENNReal.coe_zero,ite_self,add_zero,Fintype.sum_prod_type,Fin.sum_univ_three] at h
  have sel (k : ℕ) (v : I → ℝ≥0) : (∑ l,if (k,l)=(m,j) then (v l:ℝ≥0∞) else 0)=
      if k=m then (v j:ℝ≥0∞) else 0 := by by_cases e:k=m <;> simp [Prod.mk.injEq,e]
  have ident (a : Fin 3) (y : I) : C.clock.move (n,i) (a,y)=(![n+1,n,n-1] a,y) := rfl
  have rates (a : Fin 3) (y : I) : C.clock.rate (n,i) (a,y)=(![C.up n,C.stay n,C.down n] a) i y := rfl
  simp only [ident,rates,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h
  simp only [sel,ENNReal.toReal_mul,ENNReal.coe_toReal,show C.clock.speed=C.speed from rfl] at h
  rw [measureReal_def]
  rw [h]
  change ((if n+1=m then (C.up n i j:ℝ≥0∞) else 0)+(if n=m then (C.stay n i j:ℝ≥0∞) else 0)+
    (if n-1=m then (C.down n i j:ℝ≥0∞) else 0)).toReal=_
  cases n with
  | zero =>
    simp only [C.zero_down,Matrix.zero_apply,NNReal.coe_zero,ENNReal.coe_zero,ite_self,add_zero,Nat.zero_ne_add_one]
    split_ifs <;> simp [←ENNReal.coe_add]
  | succ n =>
    simp only [Nat.add_one_sub_one,Nat.add_right_cancel_iff]
    split_ifs <;> simp [←ENNReal.coe_add]

end LevelClock
end LeanQueueingTheory.Markov
