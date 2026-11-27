import LeanQueueingTheory.Queue.MultiplexerSampling

/-! # Mean delay at a typical offered cell and at a typical admitted cell -/
namespace LeanQueueingTheory.Queue.StatisticalMultiplexer.Parameters
open MeasureTheory ProbabilityTheory Markov Set
open scoped NNReal ENNReal
variable (P : Parameters) {K n : ℕ}

noncomputable def input (π : Measure (PhaseState K n)) (s : Set (PhaseState K n)) : ℝ := by
  classical exact ∑ x,if x∈s then π.real {x}*(P.arrival x.1:ℝ) else 0

noncomputable def meanDelay (hr : 0<P.service) (x : PhaseState K n) :=
  if admits x then ∫ t : ℝ,t ∂waitLaw x.2.val P.service (NNReal.coe_pos.mpr hr) else 0

/-- The chosen arrival mark may select an individual modulation phase, a
full or a nonfull buffer, or all offered cells. Rejected cells contribute
zero to a per-offer delay statistic. -/
theorem selected_delay (hr : 0<P.service) (π : Measure (PhaseState K n)) [IsProbabilityMeasure π]
    (s : Set (PhaseState K n)) [DecidablePred (·∈s)] :
    (∫ x,P.meanDelay hr x ∂sampled π (fun x => P.arrival x.1) s)=
      (∑ x,if x∈s then π.real {x}*P.arrivalWork x else 0)/((P.service:ℝ)*P.input π s) := by
  classical
  rw [sampled_mean,←div_div]
  unfold input
  congr 1
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : x∈s <;> by_cases a : admits x <;> simp [h,a,meanDelay,arrivalWork,stage_wait] ; ring
  · apply Finset.sum_congr rfl; intro x _; by_cases h : x∈s <;> simp [h]

/-- Both sampling conventions give the same total waiting per unit time.
Their denominators are the offered and the accepted intensities. -/
theorem offered_and_admitted (hn : 0<n) (hr : 0<P.service) (π : Measure (PhaseState K n)) [IsProbabilityMeasure π]
    (stat : (P.process K n).kernel.Invariant π) :
    let r:=fun x : PhaseState K n => P.arrival x.1
    let N:=∑ x,π.real {x}*(waitingCount n x.2.val:ℝ)
    (∫ x,P.meanDelay hr x ∂sampled π r univ)=N/P.input π univ ∧
    (∫ x,P.meanDelay hr x ∂sampled π r {x | admits x})=N/P.input π {x | admits x} := by
  classical
  dsimp only
  have top:=P.wait_occupation hn π stat
  have sel : (∑ x,if admits x then π.real {x}*P.arrivalWork x else 0)=∑ x,π.real {x}*P.arrivalWork x := by
    apply Finset.sum_congr rfl; intro x _
    by_cases h : admits x <;> simp [h,arrivalWork]
  rw [P.selected_delay hr π univ,P.selected_delay hr π {x | admits x}]
  simp only [mem_univ,if_true,mem_ofPred_eq,sel,top]
  constructor <;> rw [mul_div_mul_left _ _ (NNReal.coe_pos.mpr hr).ne']

end LeanQueueingTheory.Queue.StatisticalMultiplexer.Parameters
