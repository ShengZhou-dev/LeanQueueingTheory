import LeanQueueingTheory.Queue.RenewalRoot
import LeanQueueingTheory.Queue.MPH1AllLoads
import LeanQueueingTheory.Queue.PhaseClockRates

/-! # The unique subunit root in the PH/M/s rate matrix -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Markov Markov.PhaseType Matrix MeasureTheory ProbabilityTheory Set Probability.Randomization
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (T : Representation I) (g : ℝ≥0)

noncomputable def discount (z : ℝ) := g*(1-z).toNNReal
noncomputable def transform (z : ℝ) := MPH1.beta T ⬝ᵥ (T.resolvent (discount g z) *ᵥ T.exitRate)

theorem unique_root (load : PhaseClock.frequency T<g) :
    ∃! z : ℝ,z∈Ioo 0 1 ∧ transform T g z=z := by
  let A:=T.lifetime.map Real.toNNReal
  let : IsProbabilityMeasure A := Measure.isProbabilityMeasure_map (by fun_prop)
  have ae : (fun x : ℝ => (x.toNNReal:ℝ))=ᵐ[T.lifetime] (fun t => t) :=
    T.lifetime_supported.mono (fun x hx => Real.coe_toNNReal _ hx)
  have integ : Integrable (fun s : ℝ≥0 => (s:ℝ)) A := by
    apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
    exact (show Integrable (fun t : ℝ => t) T.lifetime by simpa using T.integrable_moment 1).congr ae.symm
  have mean : (∫ x : ℝ≥0,(x:ℝ) ∂A)=BatchMarkov.meanGap T := by
    rw [show A=T.lifetime.map Real.toNNReal from rfl,integral_map (by fun_prop) (by fun_prop),
      integral_congr_ae ae,BatchMarkov.gap_integral]
  have sup : 1<(g:ℝ)*BatchMarkov.meanGap T := (div_lt_iff₀ (PhaseClock.mean_pos T)).mp (by simpa [one_div,PhaseClock.frequency] using load)
  let P:=arrivals g ∘ₘ A
  obtain ⟨z,⟨hz,fix⟩,only⟩:=RenewalRoot.unique_root P (integrable_service_count A g integ)
    (by rwa [service_count_mean A g integ,mean]) (FiniteMG1.zero_arrivals_pos g A)
  have eq (u : ℝ) (hu : u∈Ioo 0 1) : RenewalRoot.pgf P u=transform T g u := by
    rw [RenewalRoot.pgf,service_pgf A g ⟨hu.1.le,hu.2.le⟩,show A=T.lifetime.map Real.toNNReal from rfl,
      integral_map (by fun_prop) (by fun_prop)]
    change _=T.transferValue (T.transfer (discount g u))
    rw [←T.lifetime_transform (discount g u).coe_nonneg]
    apply integral_congr_ae
    filter_upwards [ae] with t ht
    simp only [discount,NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr hu.2.le),ht]; ring_nf
  exact ⟨z,⟨hz,(eq z hz).symm.trans fix⟩,fun x hx => only x ⟨hx.1,(eq x hx.1).trans hx.2⟩⟩

end LeanQueueingTheory.Queue.PhaseMulti
