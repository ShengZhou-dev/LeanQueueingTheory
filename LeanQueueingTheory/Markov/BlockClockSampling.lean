import LeanQueueingTheory.Markov.BlockClockLaw

/-! # Sampling actual upward and downward labels in a stationary level clock

The joint law first draws the calendar state and then the physical
uniformization label. Disintegration of this law gives the marked
epoch rows; its common clock speed cancels when conditioning. -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {J I : Type*} [Fintype J] [Fintype I] (B : BlockClock J I)

noncomputable def marked (p : PMF (StripState J I)) :
    PMF (StripState J I × Option (Label J I)) :=
  p.bind fun x => (B.events.labels x).map (Prod.mk x)

theorem marked_atom (p : PMF (StripState J I)) (x : StripState J I) (l : Label J I) :
    B.marked p (x,some l)*(B.speed:ℝ≥0∞)=p x*(B.intensity x l:ℝ≥0∞) := by
  classical
  have at_x : B.marked p (x,some l)=p x*B.events.labels x (some l) := by
    rw [marked,PMF.bind_apply,tsum_eq_single x]
    · simp only [PMF.map_apply,Prod.mk.injEq,true_and,tsum_ite_eq']
    · intro y ne; simp [PMF.map_apply,ne.symm]
  rw [at_x,mul_assoc]
  change p x*(((B.intensity x l/B.speed:ℝ≥0):ℝ≥0∞)*B.speed)=_
  rw [←ENNReal.coe_mul,div_mul_cancel₀ _ B.positive.ne']

theorem entering (p : PMF (StripState J I)) (j : I) :
    (∑ k : J,B.marked p (.inl k,some (.inr (0,j))))*(B.speed:ℝ≥0∞)=
      ∑ k : J,p (.inl k)*(B.enter k j:ℝ≥0∞) := by rw [Finset.sum_mul]; simp only [marked_atom,intensity,if_true]

theorem leaving (p : PMF (StripState J I)) (j : J) :
    (∑ i : I,B.marked p (.inr (0,i),some (.inl j)))*(B.speed:ℝ≥0∞)=
      ∑ i : I,p (.inr (0,i))*(B.leave i j:ℝ≥0∞) := by rw [Finset.sum_mul]; simp only [marked_atom,intensity]

theorem arriving (p : PMF (StripState J I)) (n : ℕ) (j : I) :
    (∑ i : I,B.marked p (.inr (n,i),some (.inr (0,j))))*(B.speed:ℝ≥0∞)=
      ∑ i : I,p (.inr (n,i))*(B.up i j:ℝ≥0∞) := by
  rw [Finset.sum_mul]; simp only [marked_atom]; cases n <;> rfl

theorem departing (p : PMF (StripState J I)) (n : ℕ) (j : I) :
    (∑ i : I,B.marked p (.inr (n+1,i),some (.inr (2,j))))*(B.speed:ℝ≥0∞)=
      ∑ i : I,p (.inr (n+1,i))*(B.down i j:ℝ≥0∞) := by
  rw [Finset.sum_mul]; simp only [marked_atom]; rfl

end LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
