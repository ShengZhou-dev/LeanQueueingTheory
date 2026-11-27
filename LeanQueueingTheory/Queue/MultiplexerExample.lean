import LeanQueueingTheory.Queue.MultiplexerDelay

/-! # A two-phase counterexample to conditioning Little's law on the current phase -/
namespace LeanQueueingTheory.Queue.StatisticalMultiplexer.Parameters
open Markov MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

def exampleInput : Parameters := ⟨fun b => if b then 2 else 1,fun _ => 1,1⟩
def counts : PhaseState 2 1 → ℕ := fun x => match x.2.val with
  | 0 => if x.1 then 8 else 11
  | 1 => if x.1 then 13 else 14
  | _ => if x.1 then 22 else 18

private theorem sum_levels (f : Fin (2*1+1) → ℝ) : (∑ x,f x)=f 0+f 1+f 2 := Fin.sum_univ_three f

/-- Integer stationary weights, with total 86. Verified against each
transition of the physical queue by testing an arbitrary observable. -/
theorem example_balance (f : PhaseState 2 1 → ℝ) :
    ∑ x,(counts x:ℝ)*(exampleInput.process 2 1).generator f x=0 := by
  simp only [exampleInput.generator,Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [sum_levels]
  have o0 : ∀ b : Bool,offered ((b,0) : PhaseState 2 1)=(b,1) := by decide
  have o1 : ∀ b : Bool,offered ((b,1) : PhaseState 2 1)=(b,2) := by decide
  have o2 : ∀ b : Bool,offered ((b,2) : PhaseState 2 1)=(b,2) := by decide
  simp only [o0,o1,o2]
  norm_num [exampleInput,counts,serve]
  ring

theorem example_probabilities :
    let w:=fun x : PhaseState 2 1 => (counts x:ℝ)/86
    (∑ x,w x)=1 ∧
    (∑ x,if x.1=false then w x*exampleInput.arrivalWork x else 0)=14/86 ∧
    (∑ x,if x.1=false then w x*(waitingCount 1 x.2.val:ℝ) else 0)=18/86 ∧
    (∑ x,w x*exampleInput.arrivalWork x)=40/86 ∧
    (∑ x,w x*(waitingCount 1 x.2.val:ℝ))=40/86 := by
  dsimp only
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,sum_levels,counts,exampleInput,
    arrivalWork,waitingCount,admits,Fin.isValue]

/-- The six checked weights are the atom probabilities of a stationary
version of the physical multiplexer at every elapsed time. -/
theorem example_stationary :
    ∃ π : Measure (PhaseState 2 1),IsProbabilityMeasure π ∧ (exampleInput.process 2 1).kernel.Invariant π ∧
      (∀ t,(Uniformization.transition (exampleInput.process 2 1).kernel exampleInput.speed t).Invariant π) ∧
      ∀ x,π.real {x}=(counts x:ℝ)/86 := by
  apply (exampleInput.process 2 1).finite_stationary_of_tests _ (fun _ => by positivity) example_probabilities.1
  intro f
  simp only [div_mul_eq_mul_div,←Finset.sum_div,example_balance,zero_div]

end LeanQueueingTheory.Queue.StatisticalMultiplexer.Parameters
