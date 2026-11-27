import LeanQueueingTheory.Markov.LevelNecessity

/-! # QBD stability in the up-block and down-block notation -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Strip
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {J I L : Type*} [Fintype J] [Fintype I] [Nonempty I] [DecidableEq I] [Fintype L]
  [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)] (Q : Strip J I L)

noncomputable def rateBlock (d : ℤ) : Matrix I I ℝ:=fun i j => (Q.events.speed:ℝ)*
  ∑ l,if Q.delta i l=d ∧ Q.dest i l=j then (Q.mark i l:ℝ) else 0

omit [Fintype J] [Nonempty I] [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)] in
theorem block_total (d : ℤ) (i : I) : ∑ j,Q.rateBlock d i j=(Q.events.speed:ℝ)*
    ∑ l,if Q.delta i l=d then (Q.mark i l:ℝ) else 0 := by
  classical
  unfold rateBlock; rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl; intro l _
  by_cases h : Q.delta i l=d <;> simp [h]

omit [Fintype J] [Nonempty I] [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)] in
theorem mean_drift (π : I → ℝ) :
    (Q.events.speed:ℝ)*(π ⬝ᵥ Q.drift)=
      π ⬝ᵥ (Q.rateBlock 1 *ᵥ fun _ => 1)-π ⬝ᵥ (Q.rateBlock (-1) *ᵥ fun _ => 1) := by
  simp only [dotProduct,mulVec,mul_one,Finset.mul_sum,←Finset.sum_sub_distrib,Q.block_total,drift]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro l _
  obtain ⟨lo,hi⟩:=Q.skip i l
  have alternatives : Q.delta i l= -1 ∨ Q.delta i l=0 ∨ Q.delta i l=1 := by omega
  rcases alternatives with h|h|h <;> simp [h] <;> ring

/-- Exact equivalence for the continuous-time law, allowing a finite
nonhomogeneous boundary and infinitely many levels. -/
theorem block_criterion (π : I → ℝ) (unit : ∑ i,π i=1) (stat : π ᵥ* Q.background=π)
    (conn : Q.phaseConnected) (reach : Q.events.Communicates) :
    (∃ μ : Measure (StripState J I),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition Q.events.kernel Q.events.speed t).Invariant μ) ↔
    π ⬝ᵥ (Q.rateBlock 1 *ᵥ fun _ => 1)<π ⬝ᵥ (Q.rateBlock (-1) *ᵥ fun _ => 1) := by
  rw [Q.stationary_iff π unit stat conn reach]
  have e:=Q.mean_drift π
  have pos:=NNReal.coe_pos.mpr Q.events.positive
  constructor
  · intro h; linarith [mul_neg_of_pos_of_neg pos h]
  · intro h; by_contra! no; linarith [mul_nonneg pos.le no]

end LeanQueueingTheory.Markov.QuasiBirthDeath.Strip
