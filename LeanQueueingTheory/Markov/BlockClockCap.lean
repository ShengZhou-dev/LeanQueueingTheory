import LeanQueueingTheory.Markov.BlockClockLaw
import LeanQueueingTheory.Markov.FiniteBalanceSolve

/-! # Finite caps retain the phase change of a blocked arrival -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
variable {J I : Type*} [Fintype J] [Fintype I] (B : BlockClock J I)
abbrev Capped (J I : Type*) (k : ℕ) := J ⊕ (Fin (k+1) × I)

def uncap {k : ℕ} : Capped J I k → StripState J I := Sum.map id (Prod.map Fin.val id)
def clip (k : ℕ) : StripState J I → Capped J I k :=
  Sum.map id (Prod.map (fun n => ⟨min n k,by omega⟩) id)
noncomputable def capped (k : ℕ) : BoundedEvents (Capped J I k) (Label J I) where
  rate x := B.intensity (uncap x)
  move x l := clip k (target (uncap x) l)
  speed := B.speed
  positive := B.positive
  bound _ := (B.total _).le

theorem top_arrival (k : ℕ) (i j : I) :
    let x : Capped J I k:=.inr (Fin.last k,i)
    (B.capped k).rate x (.inr (0,j))=B.up i j ∧ (B.capped k).move x (.inr (0,j))=.inr (Fin.last k,j) := by
  constructor
  · cases k <;> rfl
  · cases k with
    | zero => rfl
    | succ n =>
      change Sum.inr (⟨min (n+1+1) (n+1),_⟩,j)=Sum.inr (Fin.last (n+1),j)
      simp only [Nat.min_eq_right (Nat.le_succ _)]
      rfl

variable [DecidableEq J] [DecidableEq I]
  [MeasurableSpace J] [MeasurableSpace I] [MeasurableSingletonClass J] [MeasurableSingletonClass I]

theorem finite_solution [Nonempty I] (k : ℕ) (reach : (B.capped k).Communicates) :
    ∃ π : Measure (Capped J I k),IsProbabilityMeasure π ∧
      (∀ t,(Uniformization.transition (B.capped k).kernel B.speed t).Invariant π) ∧
      ∀ i,π.real {i}=FiniteInvariant.solution (fun x y => ((B.capped k).kernel x).real {y}) i := by
  apply FiniteInvariant.exact_stationary
  intro i j
  have path:=(B.capped k).clock_path (reach i j)
  induction path with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (ENNReal.toReal_pos h.ne' (measure_ne_top _ _))

end LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
