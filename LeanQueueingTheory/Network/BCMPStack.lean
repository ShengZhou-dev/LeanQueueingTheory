import LeanQueueingTheory.Network.BCMPPositions

/-! # A preemptive-resume LCFS center with phase-type service by class -/
namespace LeanQueueingTheory.Network.BCMP.Stack
open NodeTransfer
open scoped ENNReal NNReal
variable {A C P : Type*} [DecidableEq A]

def positions : Positions A (List A) where
  insert a x y := if y=a::x then 1 else 0
  serve a x y := if x=a::y then 1 else 0

noncomputable def weight (load : A → ℝ≥0∞) (x : List A) := (x.map load).prod

variable [DecidableEq C] [DecidableEq P] [Fintype P] (ph : C → Phases P) (v : C → ℝ≥0)

theorem paired : Positions.Paired positions ph v (weight (Positions.load ph v)) := by
  constructor
  · intro a x; simp [positions,total]
  · intro a x y; by_cases h : x=a::y <;> simp [positions,h,weight]

theorem balanced [Fintype C] :
    Balanced ((positions (A := C × P)).center ph) v (weight (Positions.load ph v)) :=
  Positions.balanced (paired ph v)

end LeanQueueingTheory.Network.BCMP.Stack
