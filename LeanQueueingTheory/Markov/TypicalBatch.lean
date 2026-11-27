import LeanQueueingTheory.Markov.BatchMarkovRates

/-! # The size of a typical arriving batch, with stationary phase sampling -/
namespace LeanQueueingTheory.Markov.BatchMarkov
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {I : Type*} [Fintype I] [MeasurableSpace I]
variable (B : BatchMarkov I) (π : Measure I)

noncomputable def sizeRate (k : ℕ) : ℝ≥0∞ := ∑ i, π {i} * ∑ j, ENNReal.ofReal (B.batch k i j)
noncomputable def groupRate := ∑' k, B.sizeRate π k

theorem size_rates (a : ℕ → ℕ) :
    B.rewardRate π a = ∑' k, (a (k+1):ℝ≥0∞)*B.sizeRate π k := by
  let f := fun (i j : I) (k : ℕ) => π {i}*((a (k+1):ℝ≥0∞)*ENNReal.ofReal (B.batch k i j))
  calc
    _ = ∑' i, ∑' j, ∑' k, f i j k := by
      simp only [f,rewardRate,ENNReal.tsum_mul_left,tsum_fintype,Finset.mul_sum]
    _ = ∑' i, ∑' k, ∑' j, f i j k := tsum_congr fun i => ENNReal.tsum_comm
    _ = ∑' k, ∑' i, ∑' j, f i j k := ENNReal.tsum_comm
    _ = _ := by simp only [f,sizeRate,tsum_fintype,Finset.mul_sum,mul_left_comm]

theorem groups : B.rewardRate π (fun k => if k=0 then 0 else 1) = B.groupRate π := by
  simp [B.size_rates,groupRate]

variable [IsProbabilityMeasure π]

theorem group_finite : B.groupRate π ≠ ⊤ := by
  rw [←B.groups,rewardRate]
  simp only [Nat.succ_ne_zero,if_false,Nat.cast_one,one_mul]
  apply ENNReal.sum_ne_top.mpr
  intro i _
  apply ENNReal.mul_ne_top (measure_ne_top _ _)
  apply ENNReal.sum_ne_top.mpr
  intro j _
  rw [←ENNReal.ofReal_tsum_of_nonneg (B.nonneg · i j) (B.summable i j)]
  exact ENNReal.ofReal_ne_top

/-- A draw of k represents a batch of size k+1. -/
noncomputable def typicalSize (h : B.groupRate π≠0) : PMF ℕ :=
  ⟨fun k => B.sizeRate π k / B.groupRate π,by
    apply ENNReal.summable.hasSum_iff.mpr
    simp only [div_eq_mul_inv,ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel h (B.group_finite π)⟩

theorem size_mean (h : B.groupRate π≠0) :
    (∫⁻ k : ℕ, (k+1:ℝ≥0∞) ∂(B.typicalSize π h).toMeasure) * B.groupRate π = B.rewardRate π id := by
  rw [lintegral_countable',B.size_rates,←ENNReal.tsum_mul_right]
  apply tsum_congr; intro k
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ((k:ℝ≥0∞)+1)*(B.sizeRate π k / B.groupRate π)*B.groupRate π = _
  rw [mul_assoc,ENNReal.div_mul_cancel h (B.group_finite π)]
  simp

end LeanQueueingTheory.Markov.BatchMarkov
