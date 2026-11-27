import LeanQueueingTheory.Markov.TypicalBatch

/-! # Size-biased BMAP batch and the uniform position of a typical customer -/
namespace LeanQueueingTheory.Markov.BatchMarkov
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {I : Type*} [Fintype I] [MeasurableSpace I] (B : BatchMarkov I) (π : Measure I)

/-- Both coordinates start at zero. Each position in a size-(k+1) batch has
one copy of that batch's intensity in customer sampling. -/
noncomputable def positionRate (k l : ℕ) := if l≤k then B.sizeRate π k else 0

theorem positions_total (k : ℕ) : ∑' l,B.positionRate π k l=(k+1:ℝ≥0∞)*B.sizeRate π k := by
  rw [tsum_eq_sum (f:=B.positionRate π k) (s:=Finset.range (k+1)) (fun l hl => if_neg (by simpa [Finset.mem_range] using hl : ¬l≤k))]
  have e (l) (hl : l∈Finset.range (k+1)) : B.positionRate π k l=B.sizeRate π k :=
    if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  rw [Finset.sum_congr rfl e]
  simp

theorem position_intensity : (∑' z : ℕ × ℕ,B.positionRate π z.1 z.2)=B.rewardRate π id := by
  rw [ENNReal.tsum_prod',B.size_rates π id]
  simp only [positions_total,id_eq,Nat.cast_add,Nat.cast_one]

noncomputable def typicalPosition (pos : B.rewardRate π id≠0) (finite : B.rewardRate π id≠⊤) : PMF (ℕ × ℕ) :=
  ⟨fun z => B.positionRate π z.1 z.2/B.rewardRate π id,by
    apply ENNReal.summable.hasSum_iff.mpr
    simp only [div_eq_mul_inv,ENNReal.tsum_mul_right,position_intensity,ENNReal.mul_inv_cancel pos finite]⟩

theorem size_biased (pos : B.rewardRate π id≠0) (finite : B.rewardRate π id≠⊤) (k : ℕ) :
    (∑' l,B.typicalPosition π pos finite (k,l))=(k+1:ℝ≥0∞)*B.sizeRate π k/B.rewardRate π id := by
  change (∑' l,B.positionRate π k l/B.rewardRate π id)=_
  simp only [div_eq_mul_inv,ENNReal.tsum_mul_right,positions_total]

theorem uniform_position (pos : B.rewardRate π id≠0) (finite : B.rewardRate π id≠⊤) (k l : ℕ) :
    B.typicalPosition π pos finite (k,l)=
      if l≤k then (∑' j,B.typicalPosition π pos finite (k,j))/(k+1:ℝ≥0∞) else 0 := by
  rw [B.size_biased]
  change (if l≤k then B.sizeRate π k else 0)/B.rewardRate π id=_
  by_cases h:l≤k
  · simp only [if_pos h,div_eq_mul_inv]
    calc
      _ = ((k+1:ℝ≥0∞)*(k+1:ℝ≥0∞)⁻¹)*(B.sizeRate π k*(B.rewardRate π id)⁻¹) := by
        rw [ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]
      _ = _ := by ac_rfl
  · simp [h]

theorem label_tail (pos : B.rewardRate π id≠0) (finite : B.rewardRate π id≠⊤) (l : ℕ) :
    (∑' k,B.typicalPosition π pos finite (k,l))=
      (∑' k,if l≤k then B.sizeRate π k else 0)/B.rewardRate π id := by
  change (∑' k,(if l≤k then B.sizeRate π k else 0)/B.rewardRate π id)=_
  rw [div_eq_mul_inv,←ENNReal.tsum_mul_right]; rfl

end LeanQueueingTheory.Markov.BatchMarkov
