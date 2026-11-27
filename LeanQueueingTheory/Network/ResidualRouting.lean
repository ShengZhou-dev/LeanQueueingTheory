import LeanQueueingTheory.Network.ServiceTransfer
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Routing a completed position and resampling only new work -/
namespace LeanQueueingTheory.Network.ResidualNetwork
open MeasureTheory Set ProbabilityTheory ServiceBox
open scoped ENNReal
variable {S : Type*} (A : Cell)

private noncomputable def chooseZero (m : Position A → Bool) : Position A :=
  if h : ∃ i, m i = true then h.choose else 0

noncomputable def winner (r : Ages A.jobs) := chooseZero A (fun i => if r i = 0 then true else false)

@[fun_prop] theorem measurable_winner : Measurable (winner A) := by
  apply (measurable_of_finite (chooseZero A)).comp
  apply measurable_pi_lambda
  intro i
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const) measurable_const measurable_const

theorem winner_completed (j : Position A) : ∀ᵐ r ∂productLaw A.work (some j) false, winner A r = j := by
  let M := slotLaw A.work (some j) false
  have p (i) := (measurePreserving_eval M i).quasiMeasurePreserving
  have zero : ∀ᵐ r ∂Measure.pi M, r j = 0 := (p j).ae (p := fun y => y = 0) (by simp [M,slotLaw])
  have rest : ∀ᵐ r ∂Measure.pi M, ∀ i ≠ j, r i ≠ 0 := by
    simp only [ae_all_iff]
    intro i hi
    apply (p i).ae (p := fun y => y ≠ 0)
    have h : M i = (A.work i).residual := by simp [M,slotLaw,Ne.symm hi]
    change ∀ᵐ x ∂M i, x ≠ 0
    rw [h]
    let : NullSingletonClass (A.work i).residual := inferInstanceAs
      (NullSingletonClass (volume.withDensity (LeanQueueingTheory.ContinuousTime.Renewal.survivalDensity (A.work i).law)))
    exact Measure.ae_ne _ _
  filter_upwards [zero,rest] with r hj ho
  let m := fun i => if r i=0 then true else false
  have existsJ : ∃ i, m i = true := ⟨j,by simp [m,hj]⟩
  change chooseZero A m = j
  rw [chooseZero,dif_pos existsJ]
  by_contra ne
  exact ho _ ne (by simpa [m] using existsJ.choose_spec)

variable {C : S → Cell} {H : (x : S) → Position (C x) → Type*}

structure Dispatcher (C : S → Cell) (H : (x : S) → Position (C x) → Type*) where
  choice : ∀ x j, PMF (H x j)
  destination : ∀ x j, H x j → S
  tag : ∀ x j (h : H x j), Position (C (destination x j h))
  transfer : ∀ x j (h : H x j), Transfer (C x) (C (destination x j h)) j (tag x j h)

namespace Dispatcher
variable [MeasurableSpace S] [∀ x j, Countable (H x j)] (D : Dispatcher C H)

noncomputable def branch (x : S) (j : Position (C x)) (h : H x j) : Kernel (Ages (C x).jobs) (State S) :=
  (D.transfer x j h).kernel.map (pack C (D.destination x j h))

instance (x : S) (j : Position (C x)) (h : H x j) : IsMarkovKernel (D.branch x j h) :=
  Kernel.IsMarkovKernel.map _ (measurable_pack C _)

noncomputable def atFace (x : S) (j : Position (C x)) : Kernel (Ages (C x).jobs) (State S) where
  toFun r := Measure.sum fun h => D.choice x j h • D.branch x j h r
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.sum_apply _ hs,Measure.smul_apply,smul_eq_mul]
    exact Measurable.tsum fun h => measurable_const.mul ((D.branch x j h).measurable_coe hs)

instance (x : S) (j : Position (C x)) : IsMarkovKernel (D.atFace x j) := by
  constructor
  intro r
  constructor
  change Measure.sum _ univ = 1
  simp only [Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,PMF.tsum_coe]

variable [Countable S] [MeasurableSingletonClass S]

private noncomputable def select (x : S) (r : Ages (C x).jobs) := D.atFace x (winner (C x) r) r

omit [Countable S] [MeasurableSingletonClass S] in
private theorem measurable_select (x : S) : Measurable (D.select x) := by
  let M : Position (C x) × Ages (C x).jobs → Measure (State S) := fun p => D.atFace x p.1 p.2
  have m : Measurable M := measurable_from_prod_countable_right (f := M) fun j => (D.atFace x j).measurable
  change Measurable (M ∘ (fun r : Ages (C x).jobs => (winner (C x) r,r)))
  exact m.comp ((measurable_winner (C x)).prodMk measurable_id)

noncomputable def kernel : Kernel (State S) (State S) where
  toFun z := D.select z.1 (read C z.1 z.2)
  measurable' := measurable_from_prod_countable_right (f := fun z : State S => D.select z.1 (read C z.1 z.2))
    fun x => (D.measurable_select x).comp (measurable_read C x)

instance : IsMarkovKernel D.kernel := ⟨fun z => inferInstanceAs
  (IsProbabilityMeasure (D.atFace z.1 (winner _ (read C z.1 z.2)) (read C z.1 z.2)))⟩

/-- A discrete balance equation on tagged positions suffices for the full
continuous residual-work state, including across a change of population. -/
def Balanced (w : S → ℝ≥0∞) : Prop := ∀ g : (x : S) → Position (C x) → ℝ≥0∞,
  (∑' x, w x*(∑ j, ENNReal.ofReal ((C x).speed j)*
    ∑' h, D.choice x j h*g (D.destination x j h) (D.tag x j h))) =
    ∑' x, w x*(∑ j, ENNReal.ofReal ((C x).speed j)*g x j)

theorem routed (w : S → ℝ≥0∞) (hw : D.Balanced w) :
    (eventLaw C w false).bind D.kernel = eventLaw C w true := by
  apply Measure.ext_of_lintegral
  intro f hf
  let g := fun (x : S) (j : Position (C x)) => ∫⁻ r, f (pack C x r) ∂productLaw (C x).work (some j) true
  have branchE (x : S) (j : Position (C x)) (h : H x j) :
      (∫⁻ r, (∫⁻ z, f z ∂D.branch x j h r) ∂productLaw (C x).work (some j) false) =
        g (D.destination x j h) (D.tag x j h) := by
    simp only [branch,Kernel.lintegral_map _ (measurable_pack C _) _ hf]
    rw [← Measure.lintegral_bind (D.transfer x j h).kernel.aemeasurable
      (show AEMeasurable (fun y => f (pack C (D.destination x j h) y)) _ from
        (hf.comp (measurable_pack C _)).aemeasurable),(D.transfer x j h).transfer_law]
  have out (x : S) (j : Position (C x)) :
      (∫⁻ r, (∫⁻ y, f y ∂D.kernel (pack C x r)) ∂productLaw (C x).work (some j) false) =
        ∑' h, D.choice x j h*g (D.destination x j h) (D.tag x j h) := by
    have ae : ∀ᵐ r ∂productLaw (C x).work (some j) false, D.kernel (pack C x r) =
        Measure.sum (fun h => D.choice x j h • D.branch x j h r) := by
      filter_upwards [winner_completed (C x) j] with r hr
      change D.atFace x (winner (C x) (read C x (pack C x r).2)) (read C x (pack C x r).2) = _
      rw [read_pack,hr]; rfl
    rw [lintegral_congr_ae (ae.mono fun r eq => congrArg (fun ν : Measure (State S) => ∫⁻ z, f z ∂ν) eq)]
    simp only [lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul]
    rw [lintegral_tsum (f := fun h r => D.choice x j h*(∫⁻ z, f z ∂D.branch x j h r))
      (fun h => (measurable_const.mul (hf.lintegral_kernel (κ := D.branch x j h))).aemeasurable)]
    simp_rw [lintegral_const_mul _ (hf.lintegral_kernel (κ := D.branch x j _)),branchE]
  rw [Measure.lintegral_bind D.kernel.aemeasurable hf.aemeasurable,eventLaw,eventLaw,
    mixture_integral C w _ hf.lintegral_kernel,mixture_integral C w _ hf]
  simp only [clockFlux,lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul,out]
  exact hw g

theorem product_stationary (w : S → ℝ≥0∞) [IsFiniteMeasure (eventLaw C w true)]
    (h : D.Balanced w) {f : State S → ℝ≥0∞} (hf : Measurable f) (bound : ∀ z, f z ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ z, LeanQueueingTheory.Markov.ServiceFlight.future (dynamics C D.kernel) f (z,t) ∂timeLaw C w) =
      ∫⁻ z, f z ∂timeLaw C w :=
  stationary C w D.kernel (D.routed w h) hf bound ht

end Dispatcher
end LeanQueueingTheory.Network.ResidualNetwork
