import LeanQueueingTheory.Markov.StationaryProposals
import LeanQueueingTheory.Probability.RegenerativeSequence

/-! # Output marks of a stationary chain

If a recorded mark and the next state split into a product in one stationary
step, recording successive actual marks yields an iid stream. The rest of the
innovations is retained on the same sample throughout.
-/
namespace LeanQueueingTheory.Markov.MarkedOutput
open MeasureTheory ProbabilityTheory
open LeanQueueingTheory.Probability.IidSequence LeanQueueingTheory.Probability.RegenerativeSequence
variable {E M F : Type*} [MeasurableSpace E] [MeasurableSpace M] [MeasurableSpace F]
    (record : E × M → F) (step : E × M → E)

def first (z : E × (ℕ → M)) := record (z.1,z.2 0)
def restart (z : E × (ℕ → M)) := (step (z.1,z.2 0),suffix 1 z.2)
def marks := observations (first record) (restart step)

theorem measurable_marks (hf : Measurable record) (hs : Measurable step) :
    Measurable (marks record step) := by
  have hm : Measurable (fun z : E × (ℕ → M) => (z.1,z.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have h : Measurable (restart step) := (hs.comp hm).prodMk ((measurable_suffix 1).comp measurable_snd)
  exact measurable_pi_iff.mpr (fun i => (hf.comp hm).comp (h.iterate i))

theorem iid (hf : Measurable record) (hs : Measurable step)
    (π : Measure E) [IsProbabilityMeasure π] (μ : Measure M) [IsProbabilityMeasure μ]
    (ρ : Measure F) [IsProbabilityMeasure ρ]
    (one : HasLaw (fun z => (record z,step z)) (ρ.prod π) (π.prod μ)) :
    HasLaw (marks record step) (Measure.infinitePi (fun _ : ℕ => ρ))
      (π.prod (Measure.infinitePi (fun _ : ℕ => μ))) := by
  let Q := Measure.infinitePi (fun _ : ℕ => μ)
  have head : MeasurePreserving (fun w : ℕ → M => (w 0,suffix 1 w)) Q (μ.prod Q) :=
    (head_tail_law μ).measurePreserving ((measurable_pi_apply 0).prodMk (measurable_suffix 1))
  have hm : Measurable (fun z : E × (ℕ → M) => (z.1,z.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  apply iid_law _ ρ (first record) (restart step) (hf.comp hm)
    ((hs.comp hm).prodMk ((measurable_suffix 1).comp measurable_snd))
  have unpack := ((measurePreserving_prodAssoc π μ Q).symm).comp ((MeasurePreserving.id π).prod head)
  have obs := (one.measurePreserving (hf.prodMk hs)).prod (MeasurePreserving.id Q)
  exact ((measurePreserving_prodAssoc ρ π Q).comp (obs.comp unpack)).hasLaw

end LeanQueueingTheory.Markov.MarkedOutput
