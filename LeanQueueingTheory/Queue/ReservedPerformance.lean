import LeanQueueingTheory.Queue.MovableBoundary
import LeanQueueingTheory.Markov.CycleRewards

/-! # Blocking and total accumulated delay in shared-channel pools -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov QuasiBirthDeath RandomMapChain MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
variable {s : ℕ} (P : Pool s) (m : ℕ) (borrow : Bool)

def rejected (x : ReservedState s) : Prop :=
  let i:=coordinates s _ x
  m ≤ i.2.val ∧ (borrow=false ∨ s ≤ i.1+i.2.val)

def waitingPopulation (x : ReservedState s) : ℕ :=
  let i:=coordinates s _ x
  i.1-(s-i.2.val)

def waitingLabels (x : ReservedState s) (labels : ℕ ↪ ℕ) : Finset ℕ :=
  let i:=coordinates s _ x
  (Finset.Ico (s-i.2.val) i.1).map labels

theorem waiting_slots (X : ℕ → ReservedState s) (who : ℕ → ℕ ↪ ℕ) (h : ℕ → ℝ≥0∞) :
    (∑' c : ℕ,∑' n : ℕ,if c∈waitingLabels (X n) (who n) then h n else 0)=
      ∑' n : ℕ,(waitingPopulation (X n):ℝ≥0∞)*h n := by
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro n
  rw [tsum_eq_sum (s := waitingLabels (X n) (who n)) (fun i hi => if_neg hi)]
  rw [Finset.sum_congr rfl (g := fun _ => h n) (fun i hi => if_pos hi),Finset.sum_const,nsmul_eq_mul]
  simp [waitingLabels,waitingPopulation]

/-- The normalized Green occupation of one excursion gives all level and
phase probabilities. Each coefficient is computed from finite powers of
the killed event kernel starting at the empty pool. -/
theorem boundary_solution (π : Measure (ReservedState s)) [IsProbabilityMeasure π]
    (inv : (P.policyStrip m borrow).events.kernel.Invariant π) (x : ReservedState s) :
    let K:=(P.policyStrip m borrow).events.kernel
    let o:=origin s
    π {x}=(∑' n : ℕ,(killed K o ^ n) o {x})/(∑' n : ℕ,(killed K o ^ n) o univ) := by
  obtain ⟨_,_,eq⟩:=(P.policyStrip m borrow).events.cycle_law π inv _ (P.policy_drain m borrow)
  simp only
  rw [←eq,Measure.smul_apply]; simp only [occupation,Measure.sum_apply _ (measurableSet_singleton _),
    Measure.sum_apply _ .univ,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- Normalize the actual loss offer mark on an independent uniformization
interval. The pre-arrival blocked fraction equals the corresponding
calendar probability because the offered loss rate is constant. -/
theorem loss_probability (π : Measure (ReservedState s)) [IsProbabilityMeasure π] (pos : 0<P.lossArrival) :
    (cond (π.prod volume) (univ ×ˢ Ioc (0:ℝ) (P.lossArrival:ℝ)))
      (Prod.fst ⁻¹' {x | rejected m borrow x})=π {x | rejected m borrow x} := by
  let F : Set (ReservedState s):={x | rejected m borrow x}
  let A:=Ioc (0:ℝ) (P.lossArrival:ℝ)
  have h : (univ ×ˢ A) ∩ Prod.fst ⁻¹' F=F ×ˢ A := by ext; simp [and_comm]
  rw [cond_apply (MeasurableSet.univ.prod measurableSet_Ioc),h,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]
  have eq : volume A=(P.lossArrival:ℝ≥0∞) := by simp [A,Real.volume_Ioc]
  rw [eq,mul_left_comm,ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr pos.ne') ENNReal.coe_ne_top,mul_one]

/-- All waiting periods count, including periods following preemption.
The numerator is the expected time accumulated in one return cycle and
the denominator is the expected number of delay offers in that cycle. -/
theorem waiting_per_arrival (π : Measure (ReservedState s)) [IsProbabilityMeasure π]
    (inv : (P.policyStrip m borrow).events.kernel.Invariant π) (pos : 0<P.delayArrival) :
    let J:=(P.policyStrip m borrow).events
    J.cycleReward (origin s) (fun x => (waitingPopulation x:ℝ≥0∞)/J.speed)/
      J.cycleReward (origin s) (fun _ => (P.delayArrival:ℝ≥0∞)/J.speed)=
      (∑' x,π {x}*(waitingPopulation x:ℝ≥0∞))/(P.delayArrival:ℝ≥0∞) := by
  have h:=(P.policyStrip m borrow).events.per_arrival_reward π inv _ (P.policy_drain m borrow) _ pos
    (fun x => (waitingPopulation x:ℝ≥0∞))
  simpa only [lintegral_countable',mul_comm] using h

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool
