import LeanQueueingTheory.Network.ResidualStationarity
import Mathlib.Probability.HasLaw

/-! # Independent work draws and transfer of surviving service positions -/
namespace LeanQueueingTheory.Network.ResidualNetwork
open MeasureTheory Set ProbabilityTheory ServiceBox
open scoped ENNReal

private theorem coordinate_law {I J : Type*} [Fintype I] [Fintype J]
    (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (pick : J ↪ I) :
    HasLaw (fun x : I → ℝ => fun j => x (pick j)) (Measure.pi fun j => μ (pick j)) (Measure.pi μ) := by
  have h : iIndepFun (fun i (x : I → ℝ) => x i) (Measure.pi μ) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  exact (h.precomp pick.injective).hasLaw_pi fun j =>
    ⟨(measurable_pi_apply _).aemeasurable,(measurePreserving_eval μ (pick j)).map_eq⟩

variable (A B : Cell)
abbrev Position (A : Cell) := Fin (A.jobs+1)

/-- A surviving position reads its previous residual. A new position draws
the class service law. Distinct target positions read independent inputs. -/
structure Transfer (j : Position A) (k : Position B) where
  pick : Position B ↪ Position A ⊕ Position B
  same : ∀ i, Sum.elim (slotLaw A.work (some j) false) (fun l => (B.work l).law) (pick i) =
    slotLaw B.work (some k) true i

namespace Transfer
variable {A B} {j : Position A} {k : Position B} (T : Transfer A B j k)

def assign (r : Ages A.jobs) (s : Ages B.jobs) : Ages B.jobs := fun l => Sum.elim r s (T.pick l)

@[fun_prop] theorem measurable_assign : Measurable (Function.uncurry T.assign) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun z : Ages A.jobs × Ages B.jobs => Sum.elim z.1 z.2 (T.pick i))
  cases T.pick i with
  | inl l => exact (measurable_pi_apply l).comp measurable_fst
  | inr l => exact (measurable_pi_apply l).comp measurable_snd

noncomputable def kernel : Kernel (Ages A.jobs) (Ages B.jobs) :=
  ((Kernel.id ×ₖ Kernel.const _ (Measure.pi fun l => (B.work l).law))).map (Function.uncurry T.assign)

instance : IsMarkovKernel T.kernel := Kernel.IsMarkovKernel.map _ T.measurable_assign

theorem transfer_law : (productLaw A.work (some j) false).bind T.kernel = productLaw B.work (some k) true := by
  let μ := slotLaw A.work (some j) false
  let ν := fun l => (B.work l).law
  let ξ : Position A ⊕ Position B → Measure ℝ := Sum.elim μ ν
  let : ∀ l, IsProbabilityMeasure (ξ l) := fun l => by cases l <;> dsimp [ξ,μ,ν] <;> infer_instance
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Position A ⊕ Position B => ℝ)
  have P : MeasurePreserving e.symm ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi ξ) :=
    (measurePreserving_sumPiEquivProdPi ξ).symm
  have law := coordinate_law ξ T.pick
  have eq : (fun i => ξ (T.pick i)) = slotLaw B.work (some k) true := funext T.same
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_bind T.kernel.aemeasurable hf.aemeasurable]
  have inner (r : Ages A.jobs) : (∫⁻ y, f y ∂T.kernel r) =
      ∫⁻ s, f (T.assign r s) ∂Measure.pi ν := by
    rw [kernel,Kernel.lintegral_map _ T.measurable_assign r hf,Kernel.lintegral_prod _ _ _ (g := fun z => f (Function.uncurry T.assign z)) (hf.comp T.measurable_assign)]
    simp [Kernel.id_apply,Kernel.const_apply,Function.uncurry,ν]
  simp_rw [inner]
  have mf : Measurable (fun z : Ages A.jobs × Ages B.jobs => f (T.assign z.1 z.2)) := hf.comp T.measurable_assign
  rw [← lintegral_prod _ mf.aemeasurable]
  change (∫⁻ z, f (T.assign z.1 z.2) ∂(Measure.pi μ).prod (Measure.pi ν)) = _
  have lift : (fun z : Ages A.jobs × Ages B.jobs => T.assign z.1 z.2) =
      (fun r : Position A ⊕ Position B → ℝ => fun i => r (T.pick i)) ∘ e.symm := rfl
  rw [← lintegral_map hf (show Measurable (fun z : Ages A.jobs × Ages B.jobs => T.assign z.1 z.2) from T.measurable_assign),lift,
    ← Measure.map_map (show Measurable (fun r : Position A ⊕ Position B → ℝ => fun i => r (T.pick i)) from
      measurable_pi_lambda _ fun l => measurable_pi_apply (T.pick l)) e.symm.measurable,P.map_eq,law.map_eq,eq]
  rfl

end Transfer

end LeanQueueingTheory.Network.ResidualNetwork
