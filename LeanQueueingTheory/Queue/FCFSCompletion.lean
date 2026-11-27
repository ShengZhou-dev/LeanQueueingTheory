import LeanQueueingTheory.ContinuousTime.PoissonEpochLaw
import LeanQueueingTheory.Probability.ExponentialMoments

/-! # FCFS observation using the remaining service completions

For n people already present and s servers, service starts at the
(n+1-s)-th completion if all servers are occupied. Later arrivals cannot
change that position. Taking an offset of zero gives the departure time in
a single-server queue.
-/
namespace LeanQueueingTheory.Queue.FCFS
open MeasureTheory ProbabilityTheory Set LeanQueueingTheory.ContinuousTime
open scoped ENNReal NNReal

noncomputable def completion (s n : ℕ) (p : ℝ≥0 → ℕ) : ℝ :=
  if s ≤ n then Epochs.readTime (n-s) p else 0

theorem nonneg (s n : ℕ) (p : ℝ≥0 → ℕ) : 0 ≤ completion s n p := by
  unfold completion
  split
  · exact ENNReal.toReal_nonneg
  · rfl

theorem measurable_completion (s : ℕ) :
    Measurable (fun z : ℕ × (ℝ≥0 → ℕ) => completion s z.1 z.2) := by
  apply measurable_from_prod_countable_right
  intro n
  by_cases h : s ≤ n
  · simpa only [completion,if_pos h] using Epochs.measurable_readTime (n-s)
  · simp only [completion,if_neg h]
    exact measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}

/-- The tail of the actual completion time is a comparison between the
observable queue length and the future count. No event-time density is needed. -/
theorem completion_tail (h : IsPoissonProcess N r P) (hr : 0 < r) (π : Measure ℕ)
    [IsProbabilityMeasure π] (s : ℕ) (t : ℝ≥0) :
    (π.prod P).real {z | (t:ℝ) < completion s z.1 (fun u => N u z.2)} =
      ((Probability.Poisson.countLaw r t).prod π).real {z : ℕ × ℕ | s+z.1 ≤ z.2} := by
  have key := (Measure.quasiMeasurePreserving_snd (μ := π) (ν := P)).tendsto_ae (Epochs.readTime_gt_iff hr h t)
  have eq : {z : ℕ × Ω | (t:ℝ) < completion s z.1 (fun u => N u z.2)} =ᵐ[π.prod P]
      {z : ℕ × Ω | s + N t z.2 ≤ z.1} := by
    filter_upwards [key] with z hz
    apply propext
    change (t:ℝ) < completion s z.1 (fun u => N u z.2) ↔ s + N t z.2 ≤ z.1
    change ∀ i, (t:ℝ) < Epochs.readTime i (fun u => N u z.2) ↔ N t z.2 ≤ i at hz
    unfold completion
    split_ifs with hn
    · rw [hz]
      omega
    · have ht := t.coe_nonneg
      constructor
      · intro hh; exact (ht.not_gt hh).elim
      · intro hh; omega
  rw [measureReal_congr eq]
  have hl := ((h.count_law t).measurePreserving (h.measurable t)).prod (MeasurePreserving.id π)
  exact (hl.comp (Measure.measurePreserving_swap (μ := π) (ν := P))).hasLaw.measureReal_eq
    (p := fun z => s+z.1 ≤ z.2) MeasurableSet.of_discrete

end LeanQueueingTheory.Queue.FCFS
