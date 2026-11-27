import LeanQueueingTheory.Markov.DrivenKernel
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.ConditionalProbability

/-! # Observations at marked stationary proposals

On the product of an independently sampled stationary state and fresh
innovations, the pre-proposal state at any fixed proposal index is stationary
and independent of the entire unused sequence. Conditioning on a specified
type of proposal leaves the pre-arrival state and all later innovations in
product distribution.
-/
namespace LeanQueueingTheory.Markov.MarkedChain
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability.IidSequence
open scoped ENNReal
variable {E M : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  [MeasurableSpace M] [Nonempty M] (step : E → M → E) (hs : ∀ i, Measurable (step i))
  (μ : Measure M) [IsProbabilityMeasure μ] (K : Kernel E E) (row : ∀ i, HasLaw (step i) (K i) μ)
include hs row

private noncomputable abbrev innovations (μ : Measure M) := Measure.infinitePi (fun _ : ℕ => μ)

theorem kernel_tail (n : ℕ) (i : E) : HasLaw (fun w => (after step n i w,suffix n w))
    (((K^n) i).prod (innovations μ)) (innovations μ) := by
  classical
  let extend := fun v : Fin n → M => fun j : ℕ => if h : j < n then v ⟨j,h⟩ else Classical.ofNonempty
  have hm : Measurable extend := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j < n
    · simpa only [extend,dif_pos hj] using measurable_pi_apply (⟨j,hj⟩ : Fin n)
    · simp only [extend,dif_neg hj]
      exact measurable_const
  have he : (after step n i ∘ extend) ∘ (fun w : ℕ → M => fun j : Fin n => w j) = after step n i := by
    funext w
    exact after_congr _ _ _ (fun j hj => by simp only [extend,dif_pos hj])
  have h := (prefix_indep_suffix μ n).comp ((measurable_after_of_countable_states step hs n i).comp hm) measurable_id
  rw [he] at h
  exact h.hasLaw_prod (kernel_law step hs μ K row n i) (suffix_law μ n)

theorem stationary_tail (π : Measure E) [IsProbabilityMeasure π] (hπ : K.Invariant π) (n : ℕ) :
    HasLaw (fun z : E × (ℕ → M) => (after step n z.1 z.2,suffix n z.2))
      (π.prod (innovations μ)) (π.prod (innovations μ)) := by
  have powers (k : ℕ) : (K^k).Invariant π := by
    induction k with
    | zero => change Kernel.id ∘ₘ π = π; simp
    | succ j ih => exact ih.comp hπ
  let P := innovations μ
  let X := fun z : E × (ℕ → M) => (after step n z.1 z.2,suffix n z.2)
  have hx : Measurable X := (measurable_from_prod_countable_right (measurable_after_of_countable_states step hs n)).prodMk
    ((measurable_suffix n).comp measurable_snd)
  refine ⟨hx.aemeasurable,Measure.ext_prod (fun {A B} hA hB => ?_)⟩
  change (π.prod P).map X (A ×ˢ B) = _
  rw [Measure.map_apply hx (hA.prod hB), Measure.prod_apply (hx (hA.prod hB)),Measure.prod_prod]
  have he (i : E) : P (Prod.mk i ⁻¹' (X ⁻¹' (A ×ˢ B))) = (K^n) i A * P B := by
    calc
      _ = (((K^n) i).prod P) (A ×ˢ B) := (kernel_tail step hs μ K row n i).measure_eq (hA.prod hB)
      _ = _ := Measure.prod_prod _ _
  simp_rw [he]
  rw [lintegral_mul_const _ ((K^n).measurable_coe hA),← Measure.bind_apply hA (K^n).aemeasurable]
  exact congrArg (fun m : Measure E => m A * P B) (powers n)

/-- At a stationary proposal, specifying its type leaves the state just before
it and the innovations strictly after it independent with their original laws.
The joint-event form also covers a class of zero intensity. -/
theorem tagged_proposal (π : Measure E) [IsProbabilityMeasure π] (hπ : K.Invariant π) (n : ℕ)
    {A : Set E} {B : Set M} {C : Set (ℕ → M)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (π.prod (innovations μ)) {z | after step n z.1 z.2 ∈ A ∧ z.2 n ∈ B ∧ suffix (n+1) z.2 ∈ C} =
      π A * (μ B * innovations μ C) := by
  let H := (fun w : ℕ → M => (w 0,suffix 1 w)) ⁻¹' (B ×ˢ C)
  have hH : MeasurableSet H := ((measurable_pi_apply 0).prodMk (measurable_suffix 1)) (hB.prod hC)
  have eq : {z : E × (ℕ → M) | after step n z.1 z.2 ∈ A ∧ z.2 n ∈ B ∧ suffix (n+1) z.2 ∈ C} =
      (fun z => (after step n z.1 z.2,suffix n z.2)) ⁻¹' (A ×ˢ H) := by
    ext z
    change (_ ∧ _ ∧ _) ↔ (_ ∧ (suffix n z.2) 0 ∈ B ∧ suffix 1 (suffix n z.2) ∈ C)
    rw [show suffix 1 (suffix n z.2) = suffix (n+1) z.2 from funext (fun j => congrArg z.2 (Nat.add_assoc n 1 j).symm)]
    simp only [suffix,Nat.add_zero]
  rw [eq]
  calc
    _ = (π.prod (innovations μ)) (A ×ˢ H) := (stationary_tail step hs μ K row π hπ n).measure_eq (hA.prod hH)
    _ = π A * ((μ.prod (innovations μ)) (B ×ˢ C)) := by
      rw [Measure.prod_prod]
      exact congrArg (π A * ·) ((head_tail_law μ).measure_eq (p := fun z => z ∈ B ×ˢ C) (hB.prod hC))
    _ = _ := by rw [Measure.prod_prod]

/-- Conditional Palm sampling at a proposal of positive mark probability. -/
theorem conditioned_tail (π : Measure E) [IsProbabilityMeasure π] (hπ : K.Invariant π) (n : ℕ)
    {B : Set M} (hB : MeasurableSet B) (hb : μ B ≠ 0) :
    let P := π.prod (innovations μ)
    HasLaw (fun z : E × (ℕ → M) => (after step n z.1 z.2,suffix (n+1) z.2))
      P (ProbabilityTheory.cond P {z | z.2 n ∈ B}) := by
  intro P
  let F : Set (E × (ℕ → M)) := {z | z.2 n ∈ B}
  have hF : MeasurableSet F := ((measurable_pi_apply n).comp measurable_snd) hB
  have mass : P F = μ B := by
    simpa only [mem_univ,true_and,and_true,measure_univ,one_mul,mul_one,F,P] using
      tagged_proposal step hs μ K row π hπ n (A := univ) (C := univ) .univ hB .univ
  let X := fun z : E × (ℕ → M) => (after step n z.1 z.2,suffix (n+1) z.2)
  have hx : Measurable X := (measurable_from_prod_countable_right (measurable_after_of_countable_states step hs n)).prodMk
    ((measurable_suffix _).comp measurable_snd)
  let : IsProbabilityMeasure (ProbabilityTheory.cond P F) := cond_isProbabilityMeasure_of_finite (mass ▸ hb) (measure_ne_top _ _)
  refine ⟨hx.aemeasurable,Measure.ext_prod (fun {A C} hA hC => ?_)⟩
  change (ProbabilityTheory.cond P F).map X (A ×ˢ C) = _
  rw [Measure.map_apply hx (hA.prod hC),cond_apply hF,mass,Measure.prod_prod]
  have eq : F ∩ X ⁻¹' (A ×ˢ C) = {z | after step n z.1 z.2 ∈ A ∧ z.2 n ∈ B ∧ suffix (n+1) z.2 ∈ C} := by
    ext z
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    tauto
  rw [eq,tagged_proposal step hs μ K row π hπ n hA hB hC,mul_left_comm (π A),ENNReal.inv_mul_cancel_left hb (measure_ne_top _ _)]

/-- Attach an independent future clock to the sequence of innovations following
the observed proposal. This keeps all future counts on the same sample space. -/
theorem conditioned_environment {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K.Invariant π) (n : ℕ)
    {B : Set M} (hB : MeasurableSet B) (hb : μ B ≠ 0) :
    let P := π.prod (innovations μ)
    MeasurePreserving (fun z : (E × (ℕ → M)) × Ω =>
      (after step n z.1.1 z.1.2,(z.2,suffix (n+1) z.1.2)))
      ((ProbabilityTheory.cond P {z | z.2 n ∈ B}).prod Q) (π.prod (Q.prod (innovations μ))) := by
  intro P
  have h := conditioned_tail step hs μ K row π hπ n hB hb
  have hm := h.measurePreserving ((measurable_from_prod_countable_right
    (measurable_after_of_countable_states step hs n)).prodMk ((measurable_suffix _).comp measurable_snd))
  let := h.isProbabilityMeasure
  exact ((MeasurePreserving.id π).prod (Measure.measurePreserving_swap (μ := innovations μ) (ν := Q))).comp
    ((measurePreserving_prodAssoc π (innovations μ) Q).comp (hm.prod (MeasurePreserving.id Q)))

end LeanQueueingTheory.Markov.MarkedChain
