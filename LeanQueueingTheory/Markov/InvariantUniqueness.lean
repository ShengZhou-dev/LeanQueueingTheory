import LeanQueueingTheory.Markov.UniformizedGenerator
import Mathlib.MeasureTheory.Measure.Sub

/-! # Uniqueness of an invariant probability on an irreducible countable class

The common part of two stationary probabilities is subinvariant. Its total
mass is preserved, so the common part and both remaining parts are invariant.
A nonzero invariant measure gives positive mass to every reachable state.
-/
namespace LeanQueueingTheory.Markov
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

omit [Countable E] in
theorem common_singleton (μ ν : Measure E) (i : E) :
    (μ ⊓ ν) {i} = min (μ {i}) (ν {i}) := by
  apply le_antisymm (le_min ((inf_le_left : μ ⊓ ν ≤ μ) _) ((inf_le_right : μ ⊓ ν ≤ ν) _))
  let a := min (μ {i}) (ν {i})
  have leδ (m : Measure E) (ha : a ≤ m {i}) : a • Measure.dirac i ≤ m := by
    apply le_trans _ (Measure.restrict_le_self (μ := m) (s := {i}))
    rw [Measure.restrict_singleton]
    intro S
    simp only [Measure.smul_apply,smul_eq_mul]
    gcongr
  have h : a • Measure.dirac i ≤ μ ⊓ ν := le_inf (leδ μ (min_le_left ..)) (leδ ν (min_le_right ..))
  change a ≤ _
  simpa using h {i}

theorem invariant_positive (K : Kernel E E) (π : Measure E) (hπ : K.Invariant π) {i j : E}
    (hi : 0 < π {i}) (hij : Relation.ReflTransGen (fun i j : E => 0 < K i {j}) i j) : 0 < π {j} := by
  induction hij with
  | refl => exact hi
  | @tail k l _ step ih =>
    have h : π {l} = ∑' m : E, K m {l} * π {m} := by
      calc
        _ = (K ∘ₘ π) {l} := congrArg (fun q : Measure E => q {l}) hπ.symm
        _ = _ := by rw [Measure.bind_apply (measurableSet_singleton _) K.aemeasurable,lintegral_countable']
    exact (ENNReal.mul_pos step.ne' ih.ne').trans_le (h ▸ ENNReal.le_tsum k)

omit [Countable E] [MeasurableSingletonClass E] in
/-- A finite invariant measure and an arbitrary invariant measure have an
invariant common part, including when the latter has infinite total mass. -/
theorem invariant_inf (K : Kernel E E) [IsMarkovKernel K] (μ ν : Measure E)
    [IsFiniteMeasure μ] (hμ : K.Invariant μ) (hν : K.Invariant ν) : K.Invariant (μ ⊓ ν) := by
  let : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have mono (m : Measure E) (hm : K.Invariant m) (hle : μ ⊓ ν ≤ m) : K ∘ₘ (μ ⊓ ν) ≤ m := by
    apply Measure.le_iff.mpr
    intro A hA
    calc
      _ = ∫⁻ i, K i A ∂(μ ⊓ ν) := Measure.bind_apply hA K.aemeasurable
      _ ≤ ∫⁻ i, K i A ∂m := lintegral_mono' hle (fun _ => le_rfl)
      _ = m A := (Measure.bind_apply hA K.aemeasurable).symm.trans (congrArg (fun q : Measure E => q A) hm)
  apply Measure.eq_of_le_of_measure_univ_eq (le_inf (mono μ hμ inf_le_left) (mono ν hν inf_le_right))
  rw [Measure.bind_apply .univ K.aemeasurable]
  simp

omit [Countable E] [MeasurableSingletonClass E] in
theorem invariant_sub (K : Kernel E E) [IsMarkovKernel K] (μ ξ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ξ] (hm : K.Invariant μ) (hξ : K.Invariant ξ) (hle : ξ ≤ μ) :
    K.Invariant (μ-ξ) := by
  have eq : μ-ξ+ξ = μ := Measure.sub_add_cancel_of_le hle
  have add : (K ∘ₘ (μ-ξ))+ξ = (μ-ξ)+ξ := by
    conv_lhs => rhs; rw [← hξ]
    rw [← Measure.comp_add,eq,hm]
  apply Measure.ext
  intro A _
  exact (ENNReal.add_left_inj (measure_ne_top ξ A)).mp (congrArg (fun q : Measure E => q A) add)

theorem invariant_unique_of_meet (K : Kernel E E) [IsMarkovKernel K] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : K.Invariant μ) (hν : K.Invariant ν)
    (conn : ∀ i j, ∃ o, Relation.ReflTransGen (fun i j : E => 0 < K i {j}) i o ∧
      Relation.ReflTransGen (fun i j : E => 0 < K i {j}) j o) : μ = ν := by
  let ξ := μ ⊓ ν
  have h₁ : ξ ≤ μ := inf_le_left
  have h₂ : ξ ≤ ν := inf_le_right
  let : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ h₁
  have hξ : K.Invariant ξ := invariant_inf K μ ν hμ hν
  suffices leμ : μ ≤ ν by exact Measure.eq_of_le_of_measure_univ_eq leμ (by simp)
  by_contra hle
  have neμ : μ-ξ ≠ 0 := by
    intro h0
    have eq := Measure.sub_add_cancel_of_le h₁
    rw [h0,zero_add] at eq
    exact hle (eq ▸ h₂)
  have neν : ν-ξ ≠ 0 := by
    intro h0
    have eq := Measure.sub_add_cancel_of_le h₂
    rw [h0,zero_add] at eq
    have hh : ν ≤ μ := eq ▸ h₁
    exact hle (Measure.eq_of_le_of_measure_univ_eq hh (by simp)).ge
  have atom (m : Measure E) (hm : m ≠ 0) : ∃ i, 0 < m {i} := by
    by_contra! hz
    exact hm (Measure.ext_of_singleton (fun i => by simpa using (nonpos_iff_eq_zero.mp (hz i))))
  obtain ⟨i,hi⟩ := atom _ neμ
  obtain ⟨j,hj⟩ := atom _ neν
  obtain ⟨o,hio,hjo⟩ := conn i j
  have h₃ := invariant_positive K _ (invariant_sub K μ ξ hμ hξ h₁) hi hio
  have h₄ := invariant_positive K _ (invariant_sub K ν ξ hν hξ h₂) hj hjo
  rw [Measure.sub_apply (measurableSet_singleton _) h₁,show ξ {o} = _ from common_singleton μ ν o] at h₃
  rw [Measure.sub_apply (measurableSet_singleton _) h₂,show ξ {o} = _ from common_singleton μ ν o] at h₄
  rcases le_total (μ {o}) (ν {o}) with h|h <;> simp_all

theorem invariant_unique (K : Kernel E E) [IsMarkovKernel K] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : K.Invariant μ) (hν : K.Invariant ν)
    (conn : ∀ i j, Relation.ReflTransGen (fun i j : E => 0 < K i {j}) i j) : μ = ν :=
  invariant_unique_of_meet K μ ν hμ hν (fun i j => ⟨j,conn i j,.refl⟩)

end LeanQueueingTheory.Markov
