import LeanQueueingTheory.Probability.MixedPoisson

/-! # Finite-buffer M/G/1 sampled just after departures

There are k waiting places and one server, so post-departure populations
range from zero to k. The last column of the transition kernel collects
the whole overflow tail (§6.3.5).
-/
namespace LeanQueueingTheory.Queue.FiniteMG1
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

def next (k n a : ℕ) : Fin (k+1) := ⟨min k (n-1+a), by omega⟩

noncomputable def transition (k : ℕ) (service : Measure ℝ≥0) (r : ℝ≥0) :
    Kernel (Fin (k+1)) (Fin (k+1)) where
  toFun n := (Probability.Randomization.arrivals r ∘ₘ service).map (next k n)
  measurable' := Measurable.of_discrete

instance (k : ℕ) (service : Measure ℝ≥0) [IsProbabilityMeasure service] (r : ℝ≥0) :
    IsMarkovKernel (transition k service r) := ⟨fun _ =>
  Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩

theorem interior (k : ℕ) (service : Measure ℝ≥0) (r : ℝ≥0) (n j : Fin (k+1)) (hj : j.val < k) :
    transition k service r n {j} =
      if n.val-1 ≤ j.val then (Probability.Randomization.arrivals r ∘ₘ service) {j.val-(n.val-1)}
      else 0 := by
  change (Measure.map _ _) _ = _
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have interiorEq (a : ℕ) : next k n a = j ↔ n.val-1+a=j.val := by
    rw [Fin.ext_iff]
    change min k (n.val-1+a) = j.val ↔ _
    by_cases ha : k ≤ n.val-1+a
    · rw [min_eq_left ha]; omega
    · rw [min_eq_right (le_of_not_ge ha)]
  split_ifs with h
  · congr 1
    ext a
    change (next k n a = j) ↔ a = _
    rw [interiorEq]; omega
  · rw [show next k n ⁻¹' {j} = ∅ by
          ext a
          change (next k n a = j) ↔ False
          rw [interiorEq]; exact iff_false_intro (by omega),measure_empty]

theorem full (k : ℕ) (service : Measure ℝ≥0) (r : ℝ≥0) (n : Fin (k+1)) :
    transition k service r n {Fin.last k} =
      (Probability.Randomization.arrivals r ∘ₘ service) (Ici (k-(n.val-1))) := by
  change (Measure.map _ _) _ = _
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  congr 1
  ext a
  change (next k n a = Fin.last k) ↔ _ ≤ a
  rw [Fin.ext_iff]
  change min k (n.val-1+a) = k ↔ k-(n.val-1) ≤ a
  rw [min_eq_left_iff]
  omega

theorem empty_eq_one (k : ℕ) (service : Measure ℝ≥0) (r : ℝ≥0) :
    transition (k+1) service r 0 = transition (k+1) service r ⟨1,by omega⟩ := rfl

/-- Once admitted-arrival/departure level balance and busy-time conservation
are supplied, blocking and ordinary-time masses have a common normalizer. -/
theorem blocking {k : ℕ} (p : Fin (k+1) → ℝ) (time : Fin (k+1) → ℝ)
    (loss load : ℝ) (balance : ∀ i, time i = (1-loss)*p i)
    (busy : 1-time 0 = load*(1-loss)) :
    loss = 1-(load+p 0)⁻¹ ∧ ∀ i, time i = p i/(load+p 0) := by
  have h : (1-loss)*(load+p 0) = 1 := by linarith [balance 0]
  have hn : load+p 0 ≠ 0 := by intro hz; rw [hz,mul_zero] at h; norm_num at h
  have h' : 1-loss = (load+p 0)⁻¹ := (eq_div_iff hn).mpr h |>.trans (one_div _)
  refine ⟨by linarith,fun i => ?_⟩
  rw [balance,h',div_eq_mul_inv,mul_comm]

end LeanQueueingTheory.Queue.FiniteMG1
