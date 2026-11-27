import LeanQueueingTheory.Markov.MarkedOutput

/-! # Terminal state and fresh innovations after a history of output marks -/
namespace LeanQueueingTheory.Probability.RegenerativeSequence
open MeasureTheory ProbabilityTheory
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- At every cut, the complete finite output prefix and the restarted sample are
independent. Their respective laws are the finite product and the original sample law. -/
theorem prefix_restart (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (first : Ω → E) (restart : Ω → Ω) (h : MeasurePreserving (fun w => (first w,restart w)) P (μ.prod P)) (n : ℕ) :
    MeasurePreserving (fun w => ((fun i : Fin n => observations first restart w i.val),restart^[n] w))
      P ((Measure.pi (fun _ : Fin n => μ)).prod P) := by
  induction n with
  | zero =>
    let f := fun i : Fin 0 => i.elim0 (α := E)
    have eq : Measure.pi (fun _ : Fin 0 => μ)=Measure.dirac f := by
      apply Measure.ext; intro A _; by_cases ha : f∈A
      · have e : A=Set.univ := Set.eq_univ_of_forall (fun y => (Subsingleton.elim f y) ▸ ha); simp [e]
      · have e : A=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun y => (Subsingleton.elim f y) ▸ ha); simp [e]
    have fn : (fun w => ((fun i : Fin 0 => observations first restart w i.val),restart^[0] w))=Prod.mk f := by
      funext w; exact Prod.ext (Subsingleton.elim ..) rfl
    rw [eq,Measure.dirac_prod,fn]; exact ⟨measurable_prodMk_left,rfl⟩
  | succ n ih =>
    let μn := Measure.pi (fun _ : Fin n => μ)
    have m := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm.prod (MeasurePreserving.id P)).comp
      (((measurePreserving_prodAssoc μ μn P).symm).comp (((MeasurePreserving.id μ).prod ih).comp h))
    convert m using 1
    funext w; apply Prod.ext
    · ext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    · rfl

end LeanQueueingTheory.Probability.RegenerativeSequence

namespace LeanQueueingTheory.Markov.MarkedOutput
open MeasureTheory ProbabilityTheory
open LeanQueueingTheory.Probability.IidSequence LeanQueueingTheory.Probability.RegenerativeSequence
variable {E M F : Type*} [MeasurableSpace E] [MeasurableSpace M] [MeasurableSpace F]
variable (record : E × M → F) (step : E × M → E) (hf : Measurable record) (hs : Measurable step)
    (π : Measure E) [IsProbabilityMeasure π] (μ : Measure M) [IsProbabilityMeasure μ]
    (ρ : Measure F) [IsProbabilityMeasure ρ]

include hf hs

/-- Product law for the past departure flags, current state and all unused innovations. -/
theorem cut (one : HasLaw (fun z => (record z,step z)) (ρ.prod π) (π.prod μ)) (n : ℕ) :
    let Q := Measure.infinitePi (fun _ : ℕ => μ)
    MeasurePreserving (fun z => ((fun i : Fin n => marks record step z i.val),(restart step)^[n] z))
      (π.prod Q) ((Measure.pi (fun _ : Fin n => ρ)).prod (π.prod Q)) := by
  intro Q
  have head := (head_tail_law μ).measurePreserving ((measurable_pi_apply 0).prodMk (measurable_suffix 1))
  have unpack := ((measurePreserving_prodAssoc π μ Q).symm).comp ((MeasurePreserving.id π).prod head)
  have obs := (one.measurePreserving (hf.prodMk hs)).prod (MeasurePreserving.id Q)
  exact prefix_restart _ _ (first record) (restart step) ((measurePreserving_prodAssoc ρ π Q).comp (obs.comp unpack)) n

end LeanQueueingTheory.Markov.MarkedOutput
