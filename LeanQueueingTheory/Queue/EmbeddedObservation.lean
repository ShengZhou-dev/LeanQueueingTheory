import LeanQueueingTheory.Queue.ServiceEpoch
import LeanQueueingTheory.Queue.RenewalServerLaw

/-! # Departure and arrival observations on the underlying continuous-time processes -/
namespace LeanQueueingTheory.Queue.ServiceEpoch.Stream
open MeasureTheory ProbabilityTheory Set ContinuousTime Probability.Exponential Probability.IidSequence PoissonArrival
open scoped NNReal ENNReal
variable {r : ℝ≥0} (S : ServiceEpoch.Stream r) (hr : 0<r)
  (B : Measure ℝ≥0) [IsProbabilityMeasure B]

private theorem epoch_meas (n : ℕ) : Measurable (epoch n) := by
  unfold epoch idle; split_ifs
  · exact ((measurable_pi_apply 0).comp measurable_snd).add (NNReal.continuous_coe.measurable.comp measurable_fst)
  · exact measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_fst)

theorem after_meas (n : ℕ) : Measurable (S.after n) :=
  (measurable_const.add (Epochs.measurable_count (fun j => (S.measurable j).comp measurable_snd) (epoch_meas n))).sub_const 1

include hr
/-- Conditional on the current population, the next departure has the
embedded M/G/1 transition law and the arrival stream left after the
departure is independent of that new population. -/
theorem departure_restart (n : ℕ) :
    HasLaw (fun p => (S.after n p,S.future n p))
      ((FiniteMG1.unlimited r B n).prod (gapLaw r)) (B.prod (gapLaw r)) := by
  let := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  let : IsProbabilityMeasure (gapLaw (r:ℝ)) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have law:=service_restart S hr B n
  let Q:=Probability.Randomization.arrivals r ∘ₘ B
  have phi : MeasurePreserving (fun a : ℕ => n-1+a) Q (FiniteMG1.unlimited r B n) := ⟨Measurable.of_discrete,rfl⟩
  have pair := (phi.prod (MeasurePreserving.id (gapLaw (r:ℝ)))).hasLaw.comp law
  apply pair.congr
  have ae:= (Measure.quasiMeasurePreserving_snd (μ := B) (ν := gapLaw (r:ℝ))).tendsto_ae (S.departure_recursion hr n)
  filter_upwards [ae] with x hx; exact Prod.ext (hx x.1) rfl

omit [IsProbabilityMeasure B] in
/-- For each remaining horizon u, the residual counter counts exactly
the additional arrivals on the original path after the service completion. -/
theorem future_counts (n : ℕ) (u : ℝ≥0) :
    ∀ᵐ p ∂B.prod (gapLaw r), (S.epochs p.2).count (epoch n p+u) - (S.epochs p.2).count (epoch n p)=
      (S.epochs (S.future n p)).count u := by
  let := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  let : IsProbabilityMeasure (gapLaw (r:ℝ)) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have right : Measurable (fun p => (S.epochs (S.future n p)).count u) :=
    Epochs.measurable_count (fun j => (S.measurable j).comp (S.future_meas n)) measurable_const
  have left (v : ℝ) : Measurable (fun p : ℝ≥0 × Gaps => (S.epochs p.2).count (epoch n p+v)) :=
    Epochs.measurable_count (fun j => (S.measurable j).comp measurable_snd) ((epoch_meas n).add_const _)
  have zero : Measurable (fun p : ℝ≥0 × Gaps => (S.epochs p.2).count (epoch n p)) := by simpa using left 0
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((left u).sub zero) right)).mpr
  apply ae_of_all; intro t
  have fresh := restart_counts (NNReal.coe_pos.mpr hr) S.epochs S.measurable S.times t.coe_nonneg
  have transfer := Measure.tendsto_ae_map (ready_law hr n).aemeasurable
  rw [(ready_law hr n).map_eq] at transfer
  filter_upwards [transfer.eventually fresh,S.idle_shift hr] with w hw shift
  change (S.epochs w).count (epoch n (t,w)+u)-(S.epochs w).count (epoch n (t,w))=(S.epochs (S.future n (t,w))).count u
  have same:=hw (u:ℝ)
  by_cases h : n=0
  · subst n
    have add:=shift (t+u); have base:=shift t
    simp only [NNReal.coe_add,←add_assoc] at add
    simp only [epoch,idle,if_true,add,base,Nat.add_sub_add_left]
    exact same
  · simpa only [epoch,idle,if_neg h,zero_add,ready,id_eq,future] using same

end LeanQueueingTheory.Queue.ServiceEpoch.Stream

namespace LeanQueueingTheory.Queue.RenewalServers
open MeasureTheory ProbabilityTheory Set ContinuousTime Markov
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (e : Ω → Epochs) (hm : ∀ j,Measurable (fun w => (e w).time j)) {g : ℝ≥0}
  (clock : IsPoissonProcess (fun t w => (e w).count t) g P)
  (A : Measure ℝ≥0) [IsProbabilityMeasure A] (s : ℕ) (hs : 0<s)

include hm clock in
/-- Observe the pure-death path at an independent renewal gap. Starting
from the prearrival state i, the new customer first raises it to i+1. -/
theorem next_arrival (i : ℕ) :
    let K := proposal s hs
    let Q := P.prod (RandomMapChain.law K)
    let X := fun z : ℝ≥0 × (Ω × RandomMapChain.Maps ℕ) =>
      RandomMapChain.state ((e z.2.1).count z.1) (i+1) z.2.2
    HasLaw X (atArrival s hs (Probability.Randomization.arrivals g ∘ₘ A) i) (A.prod Q) := by
  intro K Q X
  have Y : Measurable (fun u : ℕ × RandomMapChain.Maps ℕ => RandomMapChain.state u.1 (i+1) u.2) :=
    measurable_from_prod_countable_right (fun n => RandomMapChain.measurable_state n _)
  have mX : Measurable X := Y.comp ((Epochs.measurable_count (fun j => (hm j).comp (measurable_fst.comp measurable_snd))
    (NNReal.continuous_coe.measurable.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd))
  refine ⟨mX.aemeasurable,?_⟩; ext D hD
  rw [Measure.map_apply mX hD,Measure.prod_apply (mX hD),gap_transition]
  apply lintegral_congr; intro t
  exact (Uniformization.path_law K clock (i+1) t).measure_eq (p := fun a => a∈D) hD

end LeanQueueingTheory.Queue.RenewalServers
