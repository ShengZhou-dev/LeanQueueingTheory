import LeanQueueingTheory.Network.ClosedProduct
import LeanQueueingTheory.Probability.Exponential
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # BCMP service centers and class chains (definition 5.5)

A customer retains its residual work under preemption. The allocation
specifies the instantaneous service rate of each position of the ordered
queue, with the oldest customer at position zero.
-/
namespace LeanQueueingTheory.Network.BCMP
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

structure RationalService where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  nonnegative : ∀ᵐ x ∂law, 0 ≤ x
  numerator : Polynomial ℝ
  denominator : Polynomial ℝ
  regular : ∀ t, 0 ≤ t → denominator.eval t ≠ 0
  transform : ∀ t, 0 ≤ t → (∫ x, Real.exp (-t*x) ∂law) = numerator.eval t / denominator.eval t

inductive Center (C : Type*) where
  | fcfs (rate : ℕ → ℝ≥0) (positive : ∀ n, 0 < rate n)
  | lcfsResume (service : C → RationalService)
  | processorSharing (service : C → RationalService)
  | infiniteServer (service : C → RationalService)

noncomputable def Center.service {C} (c : Center C) (n : ℕ) (k : C) : Measure ℝ :=
  match c with
  | .fcfs r _ => expMeasure (r n)
  | .lcfsResume B | .processorSharing B | .infiniteServer B => (B k).law

noncomputable def Center.allocation {C} (c : Center C) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  match c with
  | .fcfs .. => if i=0 then 1 else 0
  | .lcfsResume .. => if i=Fin.last n then 1 else 0
  | .processorSharing .. => ((n:ℝ)+1)⁻¹
  | .infiniteServer .. => 1

theorem service_probability {C} (c : Center C) (n : ℕ) (k : C) : IsProbabilityMeasure (c.service n k) := by
  cases c with
  | fcfs r pos => exact isProbabilityMeasure_expMeasure (show 0 < (r n : ℝ) from pos n)
  | lcfsResume B | processorSharing B | infiniteServer B => exact (B k).probability

theorem fcfs_common_tail {C : Type*} (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n)
    (n : ℕ) (k : C) {t : ℝ} (ht : 0 ≤ t) :
    ((Center.fcfs r hr).service n k).real (Ioi t) = Real.exp (-(r n*t)) :=
  Probability.Exponential.survival (show 0 < (r n : ℝ) from hr n) ht

theorem capacity {C} (c : Center C) (n : ℕ) : (∑ i, c.allocation n i) =
    match c with | .infiniteServer .. => (n:ℝ)+1 | _ => 1 := by
  cases c <;> simp [Center.allocation,show (n:ℝ)+1 ≠ 0 by positivity]

/-- Arrival rates in operational time are sped up by the local or total
population. Routing marks choose a node and a class, or exit. Closed class
chains have no external input and retain their customers. -/
structure Model (I C G : Type*) [Fintype I] where
  center : I → Center C
  chain : C → G
  closed : G → Bool
  arrival : I → C → ℕ → ℕ → ℝ≥0
  noExternal : ∀ i c n m, closed (chain c) = true → arrival i c n m = 0
  route : I → C → PMF (Option (I × C))
  stays : ∀ i c j k, route i c (some (j,k)) ≠ 0 → chain c = chain k
  noExit : ∀ i c, closed (chain c) = true → route i c none = 0

/-- The external primitive clocks are independent unit-rate Poisson
processes. Integrating the population-dependent intensity gives their
operational times; closed chains get no arrivals. -/
noncomputable def operationalTime {I C G} [Fintype I] (N : Model I C G)
    (i : I) (c : C) (localPop totalPop : ℝ → ℕ) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, (N.arrival i c (localPop u) (totalPop u) : ℝ)

theorem closed_clock {I C G} [Fintype I] (N : Model I C G) (i : I) (c : C)
    (hc : N.closed (N.chain c) = true) (localPop totalPop : ℝ → ℕ) (t : ℝ) :
    operationalTime N i c localPop totalPop t = 0 := by
  simp [operationalTime,N.noExternal i c _ _ hc]

structure Input {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I C : Type*) where
  clock : I × C → ℝ≥0 → Ω → ℕ
  poisson : ∀ ic, ContinuousTime.IsPoissonProcess (clock ic) 1 P
  independent : iIndepFun (fun ic ω t => clock ic t ω) P

theorem closed_no_arrivals {Ω I C G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype I] (N : Model I C G) (D : Input P I C) (i : I) (c : C)
    (hc : N.closed (N.chain c) = true) (localPop totalPop : ℝ → ℕ) (t : ℝ) (ω : Ω) :
    D.clock (i,c) (operationalTime N i c localPop totalPop t).toNNReal ω = 0 := by
  rw [closed_clock N i c hc]
  simpa only [Real.toNNReal_zero] using (D.poisson (i,c)).zero ω

end LeanQueueingTheory.Network.BCMP
