import LeanQueueingTheory.Probability.PoissonMoments
import LeanQueueingTheory.Probability.IndependentArray
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! # Poisson counting processes and finite superposition

The process includes nondecreasing, right-continuous natural-valued paths,
zero initial count, Poisson increment laws and independent increments. Independence
of input processes means independence of their entire coordinate maps. The
superposition theorem derives, rather than assumes, output increment independence.
This module proves closure of such processes; it does not construct a positive-rate
process from interarrival times or prove independent thinning.
-/
namespace LeanQueueingTheory.ContinuousTime
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open LeanQueueingTheory.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A pathwise version of a homogeneous Poisson counting process. -/
structure IsPoissonProcess (N : ℝ≥0 → Ω → ℕ) (rate : ℝ≥0) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (N t)
  zero : ∀ ω, N 0 ω = 0
  monotone : ∀ ω, Monotone (fun t => N t ω)
  rightContinuous : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t
  increment_law : ∀ s t, s ≤ t →
    HasLaw (fun ω => N t ω - N s ω) (Poisson.countLaw rate (t - s)) P
  independent_increments : HasIndepIncrements N P

namespace IsPoissonProcess

/-- The zero-rate process is realized on any probability space. -/
theorem zero_process [IsProbabilityMeasure P] :
    IsPoissonProcess (fun (_ : ℝ≥0) (_ : Ω) => 0) 0 P := by
  refine ⟨fun _ => measurable_const, fun _ => rfl, fun _ => monotone_const,
    fun _ _ => continuousWithinAt_const, ?_, ?_⟩
  · intro s t _
    simp only [Nat.sub_self, Poisson.countLaw_zero_rate]
    exact ⟨measurable_const.aemeasurable, by simp⟩
  · intro n t _
    have hl (_ : Fin n) : HasLaw (fun _ : Ω => (0 : ℕ)) (Measure.dirac 0) P :=
      ⟨measurable_const.aemeasurable, by simp⟩
    apply (iIndepFun_iff_hasLaw_pi_pi hl).mpr
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp only [Measure.map_const, measure_univ, one_smul]
    apply Measure.ext_of_singleton
    intro x
    classical
    by_cases hx : x = fun _ => 0
    · subst x
      simp [Measure.pi_singleton]
    · have hi : ∃ i, x i ≠ 0 := by
        by_contra! h
        exact hx (funext h)
      obtain ⟨i, hi⟩ := hi
      rw [Measure.pi_singleton]
      have hz : (Measure.dirac (fun _ : Fin n => (0 : ℕ))) {x} = 0 := by
        simp [Measure.dirac_apply', Ne.symm hx]
      rw [hz]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Measure.dirac_apply', Ne.symm hi]

/-- Counts at a fixed horizon have parameter rate times elapsed time. -/
theorem count_law {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0}
    (h : IsPoissonProcess N rate P) (t : ℝ≥0) :
    HasLaw (N t) (Poisson.countLaw rate t) P := by
  simpa only [h.zero, Nat.sub_zero, tsub_zero] using h.increment_law 0 t (by positivity)

/-- Course theorem 2.1: finite independent Poisson processes superpose. -/
theorem superposition [Fintype ι] [IsProbabilityMeasure P]
    (N : ι → ℝ≥0 → Ω → ℕ) (rate : ι → ℝ≥0)
    (hN : ∀ i, IsPoissonProcess (N i) (rate i) P)
    (hind : iIndepFun (fun i ω t => N i t ω) P) :
    IsPoissonProcess (fun t ω => ∑ i, N i t ω) (∑ i, rate i) P := by
  classical
  have hdiff (s t : ℝ≥0) (hst : s ≤ t) (ω : Ω) :
      ∑ i, (N i t ω - N i s ω) = (∑ i, N i t ω) - ∑ i, N i s ω :=
    Finset.sum_tsub_distrib _ (fun i _ => (hN i).monotone ω hst)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact Finset.measurable_sum _ (fun i _ => (hN i).measurable t)
  · intro ω
    simp only [(hN _).zero, Finset.sum_const_zero]
  · intro ω s t hst
    exact Finset.sum_le_sum (fun i _ => (hN i).monotone ω hst)
  · intro ω t
    exact tendsto_finsetSum _ (fun i _ => (hN i).rightContinuous ω t)
  · intro s t hst
    have hi := hind.comp (fun _ (p : ℝ≥0 → ℕ) => p t - p s) (fun _ => by fun_prop)
    have hl := Poisson.superposition_counts Finset.univ
      (fun i ω => N i t ω - N i s ω) rate (t - s) hi
      (fun i => by have := (hN i).measurable; fun_prop)
      (fun i => (hN i).increment_law s t hst)
    simpa only [hdiff s t hst] using hl
  · intro k t ht
    let X : ι → Fin k → Ω → ℕ := fun i j ω => N i (t j.succ) ω - N i (t j.castSucc) ω
    let μ : ι → Fin k → Measure ℕ := fun i j =>
      Poisson.countLaw (rate i) (t j.succ - t j.castSucc)
    have hord (j : Fin k) : t j.castSucc ≤ t j.succ := ht (by
      change j.val ≤ j.val + 1
      omega)
    have hr : iIndepFun (fun i ω j => X i j ω) P :=
      hind.comp (fun _ (p : ℝ≥0 → ℕ) (j : Fin k) => p (t j.succ) - p (t j.castSucc))
        (fun _ => measurable_pi_iff.mpr (fun _ => by fun_prop))
    have hw (i : ι) : iIndepFun (X i) P := (hN i).independent_increments k t ht
    have hl (i : ι) (j : Fin k) : HasLaw (X i j) (μ i j) P :=
      (hN i).increment_law _ _ (hord j)
    have hc := independent_count_columns X μ hr hw hl
    have hs := hc.comp (fun _ (v : ι → ℕ) => ∑ i, v i) (fun _ => by fun_prop)
    simpa only [Function.comp_def, X, hdiff _ _ (hord _)] using hs

end IsPoissonProcess
end LeanQueueingTheory.ContinuousTime
