import LeanQueueingTheory.Network.BCMPFirstCome
import LeanQueueingTheory.Network.BCMPStack
import LeanQueueingTheory.Network.BCMPSharing
import LeanQueueingTheory.Network.BCMPPopulation
import LeanQueueingTheory.Markov.StationaryRates

/-! # The normalized BCMP law and its continuous-time invariance

Local station equations can be supplied by the FCFS, preemptive LCFS,
processor-sharing and infinite-server constructions. Multiple open and closed
chains may coexist, and self-routing is included in the event rates.
-/
namespace LeanQueueingTheory.Network.BCMP
open NodeTransfer RoutedNodes PopulationGate MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
variable {I C G : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Fintype G] [DecidableEq G]
  {E : I → Type*} (s : (i : I) → Station C (E i)) (R : Routing (I × C))
  (e v : I × C → ℝ≥0) (w : (i : I) → E i → ℝ≥0∞) (chain : I × C → G)
  (n : (∀ i,E i) → G → ℕ) (fixed : (G → ℕ) → Prop) (gate : G → ℕ → ℝ≥0∞)

noncomputable def joint (x : ∀ i,E i) := potential n fixed gate x*product w x
noncomputable def events := rates (mechanisms (network s) R e chain) (fun c x => gate c (n x c))

variable (localLaw : ∀ i,Balanced (s i) (fun c => v (i,c)) (w i))
  (traffic : R.Traffic e v) (route : ∀ k l,chain k≠chain l → R.route k l=0)
  (population : PopulationChanges (mechanisms (network s) R e chain) n fixed)
include localLaw traffic route population

theorem flux (y : ∀ i,E i) :
    push (joint w n fixed gate) (events s R e chain n gate) y=
      joint w n fixed gate y*total (events s R e chain n gate) y :=
  balance _ _ _ _ (network_flows R e chain (service_balance s v w localLaw) traffic route)
    (compatible _ n fixed population gate) y

theorem invariant [∀ i,MeasurableSpace (E i)] [∀ i,MeasurableSingletonClass (E i)] [∀ i,Countable (E i)]
    (pos : (∑' x,joint w n fixed gate x)≠0) (finite : (∑' x,joint w n fixed gate x)≠∞)
    (c : ℝ≥0) (hc : c≠0) (bound : ∀ x,total (events s R e chain n gate) x≤c) (t : ℝ≥0) :
    (Markov.Uniformization.transition (kernel _ c hc bound) c t).Invariant
      (law (joint w n fixed gate) pos finite).toMeasure :=
  stationary _ c hc bound _ pos finite (flux s R e v w chain n fixed gate localLaw traffic route population) t

end LeanQueueingTheory.Network.BCMP

namespace LeanQueueingTheory.Network.PopulationGate
open NodeTransfer MeasureTheory ProbabilityTheory Markov
open scoped ENNReal NNReal
variable {E : Type*} (index : ℕ ≃ E) (K : Rates E) (w : E → ℝ≥0∞)

noncomputable def enumerated : Rates ℕ := fun i j => K (index i) (index j)

theorem enumerated_total (i : ℕ) : total (enumerated index K) i=total K (index i) :=
  index.tsum_eq (K (index i))

/-- Countably infinite state spaces may have unbounded rates. A finite
stationary mean intensity and finite individual rows suffice for the minimal
continuous-time transition law to preserve the normalized probability. -/
theorem invariant_finite_mean (pos : (∑' i,w (index i))≠0) (fin : (∑' i,w (index i))≠∞)
    (rows : ∀ x,total K x≠∞) (bal : ∀ x,push w K x=w x*total K x)
    (mean : Summable (fun i => (law (fun j => w (index j)) pos fin).toMeasure.real {i}*(total K (index i)).toReal))
    (t : ℝ≥0) : ((StationaryRates.generator (enumerated index K)
      (fun i => (enumerated_total index K i).trans_ne (rows _))).transition t).Invariant
      (law (fun j => w (index j)) pos fin).toMeasure := by
  apply StationaryRates.stationary
  · intro j
    simp only [law,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.normalize_apply,enumerated_total]
    have eq (i) : w (index i)*(∑' a,w (index a))⁻¹*enumerated index K i j=
        (w (index i)*K (index i) (index j))*(∑' a,w (index a))⁻¹ := by unfold enumerated; ac_rfl
    simp only [push,eq,ENNReal.tsum_mul_right]
    rw [index.tsum_eq (fun x => w x*K x (index j)),show (∑' x,w x*K x (index j))=_ from bal (index j)]
    ac_rfl
  · simpa only [enumerated_total] using mean

end LeanQueueingTheory.Network.PopulationGate
