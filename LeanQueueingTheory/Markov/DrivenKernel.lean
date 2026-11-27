import LeanQueueingTheory.Markov.MarkedChain
import Mathlib.Probability.Kernel.Composition.Comp

/-! # Transition probabilities of a chain driven by common iid innovations -/
namespace LeanQueueingTheory.Markov.MarkedChain
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability.IidSequence
variable {E M : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [MeasurableSpace M]
  (step : E → M → E) (hs : ∀ i, Measurable (step i))
include hs

theorem measurable_after_of_countable_states (n : ℕ) (i : E) : Measurable (after step n i) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ev : Measurable (fun z : E × M => step z.1 z.2) := measurable_from_prod_countable_right hs
    rw [show after step (n+1) i = fun w => step (after step n i w) (w n) from funext (after_succ_last step n i)]
    exact ev.comp (ih.prodMk (measurable_pi_apply n))

theorem kernel_law (μ : Measure M) [IsProbabilityMeasure μ] (K : Kernel E E)
    (row : ∀ i, HasLaw (step i) (K i) μ) (n : ℕ) (i : E) :
    HasLaw (after step n i) ((K^n) i) (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  induction n generalizing i with
  | zero =>
    refine ⟨measurable_const.aemeasurable,?_⟩
    change P.map (fun _ => i) = Measure.dirac i
    simp [P]
  | succ n ih =>
    have h := measurable_after_of_countable_states step hs
    refine ⟨(h _ _).aemeasurable,Measure.ext (fun B hB => ?_)⟩
    rw [Measure.map_apply (h _ _) hB]
    let D := {z : M × (ℕ → M) | after step n (step i z.1) z.2 ∈ B}
    have hm : Measurable (fun z : E × (ℕ → M) => after step n z.1 z.2) :=
      measurable_from_prod_countable_right (h n)
    have hpair : Measurable (fun z : M × (ℕ → M) => (step i z.1,z.2)) := ((hs i).comp measurable_fst).prodMk measurable_snd
    have hD : MeasurableSet D := (hm.comp hpair) hB
    have hx (m : M) : P (Prod.mk m ⁻¹' D) = (K^n) (step i m) B := (ih (step i m)).measure_eq hB
    calc
      _ = (μ.prod P) D := (head_tail_law μ).measure_eq hD
      _ = ∫⁻ j, (K^n) j B ∂K i := by
        rw [Measure.prod_apply hD]
        simp_rw [hx]
        exact (row i).lintegral_comp ((K^n).measurable_coe hB).aemeasurable
      _ = _ := by rw [_root_.pow_succ]; exact (Kernel.comp_apply' _ _ i hB).symm

end LeanQueueingTheory.Markov.MarkedChain
