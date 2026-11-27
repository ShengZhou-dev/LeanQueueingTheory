import LeanQueueingTheory.ContinuousTime.LevelCrossing
import LeanQueueingTheory.Queue.PhaseDepartures

/-! # Total stationary upcrossing and downcrossing intensity without a queue-length moment -/
namespace LeanQueueingTheory.Queue.PhaseDepartures
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem skip_free_flux {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (n m : Ω → ℕ) (hn : Measurable n) (hm : Measurable m) (same : P.map n=P.map m)
    (step : ∀ w, n w ≤ m w+1 ∧ m w ≤ n w+1) :
    P {w | n w<m w}=P {w | m w<n w} := by
  let A := fun k => {w | n w ≤ k ∧ k<m w}
  let B := fun k => {w | m w ≤ k ∧ k<n w}
  have eq (k) : P (A k)=P (B k) := by
    let C := {w | n w ≤ k ∧ m w ≤ k}
    have c : MeasurableSet C := (measurableSet_le hn measurable_const).inter (measurableSet_le hm measurable_const)
    have s₁ : n ⁻¹' Iic k = A k ∪ C := by ext w; simp [A,C]; omega
    have s₂ : m ⁻¹' Iic k = B k ∪ C := by ext w; simp [B,C]; omega
    have d₁ : Disjoint (A k) C := disjoint_left.mpr fun _ h h' => h.2.not_ge h'.2
    have d₂ : Disjoint (B k) C := disjoint_left.mpr fun _ h h' => h.2.not_ge h'.1
    have h := congrArg (fun M : Measure ℕ => M (Iic k)) same
    change P.map n (Iic k)=P.map m (Iic k) at h
    rw [Measure.map_apply hn measurableSet_Iic,Measure.map_apply hm measurableSet_Iic,s₁,s₂,
      measure_union d₁ c,measure_union d₂ c] at h
    exact (ENNReal.add_left_inj (measure_ne_top P C)).mp h
  have union {x y : Ω → ℕ} : {w | x w<y w} = ⋃ k : ℕ, {w | x w≤k ∧ k<y w} := by
    ext w; simp only [mem_ofPred_eq,mem_iUnion]; constructor
    · exact fun h => ⟨_,le_rfl,h⟩
    · rintro ⟨k,h,h'⟩; exact h.trans_lt h'
  have dj {x y : Ω → ℕ} (h : ∀ w, y w ≤ x w+1) :
      Pairwise (fun j k : ℕ => Disjoint {w | x w≤j ∧ j<y w} {w | x w≤k ∧ k<y w}) := by
    intro j k ne; apply disjoint_left.mpr; rintro w ⟨a,b⟩ ⟨c,d⟩
    have t := h w
    omega
  rw [union (x := n),union (x := m),measure_iUnion (dj (fun w => (step w).2))
    (fun _ => (measurableSet_le hn measurable_const).inter (measurableSet_lt measurable_const hm)),
    measure_iUnion (dj (fun w => (step w).1))
    (fun _ => (measurableSet_le hm measurable_const).inter (measurableSet_lt measurable_const hn))]
  exact tsum_congr eq

end LeanQueueingTheory.Queue.PhaseDepartures
