import LeanQueueingTheory.Markov.LevelClockBalance

/-! # Normalizing level weights without a recurrence or irreducibility assumption -/
namespace LeanQueueingTheory.Markov.LevelClock
open Matrix MeasureTheory ProbabilityTheory
variable {I : Type*} [Fintype I] [DecidableEq I] (C : LevelClock I)

omit [DecidableEq I] in
private theorem scale_incoming (w : ℕ → I → ℝ) (c : ℝ) (n : ℕ) :
    C.incomingRow (fun m => c • w m) n=c • C.incomingRow w n := by
  cases n <;> simp [incomingRow,smul_vecMul,smul_add]

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem normalized (w : ℕ → I → ℝ) (nn : ∀ n i,0≤w n i) {Z : ℝ} (pos : 0<Z)
    (total : HasSum (fun n : ℕ => ∑ i,w n i) Z) (balance : ∀ n,C.incomingRow w n=(C.speed:ℝ) • w n) :
    ∃ π : Measure (ℕ×I),IsProbabilityMeasure π ∧
      (∀ t,(Uniformization.transition C.clock.kernel C.speed t).Invariant π) ∧
      ∀ n i,π.real {(n,i)}=Z⁻¹*w n i := by
  have sm : Summable (fun x : ℕ×I => w x.1 x.2) := by
    apply (summable_prod_of_nonneg (fun x => nn x.1 x.2)).mpr
    exact ⟨fun n => (hasSum_fintype _).summable,by simpa only [tsum_fintype] using total.summable⟩
  have eq : (∑' x : ℕ×I,w x.1 x.2)=Z := by
    rw [sm.tsum_prod']; simpa only [tsum_fintype] using total.tsum_eq
    exact fun n => (hasSum_fintype _).summable
  apply C.from_balance (fun n => Z⁻¹ • w n) (fun n i => mul_nonneg (inv_nonneg.mpr pos.le) (nn n i))
  · exact (inv_mul_cancel₀ pos.ne') ▸ (eq ▸ sm.hasSum).mul_left Z⁻¹
  · intro n; rw [scale_incoming,balance,smul_comm]

theorem finite_weights (w : ℕ → I → ℝ) (nn : ∀ n i,0≤w n i) (k : ℕ)
    (cut : ∀ n,k<n → w n=0) (positive : 0<∑ n ∈ Finset.range (k+1),∑ i,w n i)
    (balance : ∀ n,C.incomingRow w n=(C.speed:ℝ) • w n) :
    ∃ π : Measure (ℕ×I),IsProbabilityMeasure π ∧
      (∀ t,(Uniformization.transition C.clock.kernel C.speed t).Invariant π) ∧
      ∀ n i,π.real {(n,i)}=(∑ m ∈ Finset.range (k+1),∑ j,w m j)⁻¹*w n i := by
  apply C.normalized w nn positive _ balance
  apply hasSum_sum_of_ne_finset_zero
  intro n outside; simp only [Finset.mem_range] at outside
  simp [cut n (by omega)]

end LeanQueueingTheory.Markov.LevelClock
