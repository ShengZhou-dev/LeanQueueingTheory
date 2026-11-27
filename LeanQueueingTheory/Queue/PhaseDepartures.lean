import LeanQueueingTheory.Markov.PhaseRenewal
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability

/-! # Phase and level observed at a service completion (§7.4–7.5)

Uniformize service using a common Poisson clock. Its independent mark u is
uniform on an interval containing all exit rates. A clock point at a busy
node completes service exactly when u lies below the exit rate of its phase.
Lebesgue measure suffices here because the common clock rate cancels in the
conditional law. A fresh initial phase is sampled only if customers remain.
-/
namespace LeanQueueingTheory.Queue.PhaseDepartures
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

private abbrev Sample (I : Type*) := (ℕ × I) × ℝ
def completes (e : I → ℝ≥0) : Set (Sample I) := {x | 0 < x.1.1 ∧ x.2 ∈ Ioc 0 (e x.1.2 : ℝ)}

theorem mark_meas (e : I → ℝ≥0) : MeasurableSet (completes e) := by
  have h : Measurable (fun x : Sample I => (e x.1.2 : ℝ)) :=
    (Measurable.of_discrete (f := fun i => (e i : ℝ))).comp (measurable_snd.comp measurable_fst)
  exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd h))

noncomputable def sampled (π : Measure (ℕ × I)) (e : I → ℝ≥0) :=
  ProbabilityTheory.cond (π.prod volume) (completes e)

/-- Joint mass of the post-departure level k and the phase of the service
just completed. At k=0 the endpoint has no next service phase. -/
theorem completed_phase (π : Measure (ℕ × I)) [IsProbabilityMeasure π] (e : I → ℝ≥0) (k : ℕ) (i : I) :
    (sampled π e) (Prod.fst ⁻¹' {(k+1,i)}) =
      ((π.prod volume) (completes e))⁻¹ * (π {(k+1,i)} * (e i : ℝ≥0∞)) := by
  have setEq : completes e ∩ Prod.fst ⁻¹' {(k+1,i)} =
      ({(k+1,i)} : Set (ℕ × I)) ×ˢ Ioc 0 (e i : ℝ) := by
    ext ⟨⟨n,j⟩,u⟩
    simp only [completes,mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_singleton_iff,mem_prod]
    constructor
    · rintro ⟨⟨_,hu⟩,he⟩
      cases he
      exact ⟨rfl,hu⟩
    · rintro ⟨he,hu⟩
      cases he
      exact ⟨⟨Nat.zero_lt_succ _,hu⟩,rfl⟩
  rw [sampled,cond_apply (mark_meas e),setEq,Measure.prod_prod,Real.volume_Ioc]
  simp

/-- Splitting the population event into its disjoint service phases yields
the exit-rate-weighted stationary row in (7.5.16–17). -/
theorem post_level (π : Measure (ℕ × I)) [IsProbabilityMeasure π] (e : I → ℝ≥0) (k : ℕ) :
    (sampled π e) {x | x.1.1=k+1} =
      ((π.prod volume) (completes e))⁻¹ * ∑ i, π {(k+1,i)} * (e i : ℝ≥0∞) := by
  have eSet : {x : Sample I | x.1.1=k+1} = ⋃ i : I, Prod.fst ⁻¹' {(k+1,i)} := by
    ext ⟨⟨n,i⟩,u⟩; simp
  rw [eSet,measure_iUnion,tsum_fintype]
  · simp_rw [completed_phase,Finset.mul_sum]
  · intro i j hij
    exact Disjoint.preimage Prod.fst (by simp [hij])
  · intro i; exact measurable_fst (measurableSet_singleton _)

/-- If there is someone left, the new service phase has initial law beta,
independently of the completion mark. This yields the rank-one down block. -/
theorem post_phase (π : Measure (ℕ × I)) [IsProbabilityMeasure π] (e : I → ℝ≥0)
    (β : Measure I) [IsProbabilityMeasure β] (k : ℕ) (j : I) :
    ((sampled π e).prod β) ({x | x.1.1 = k+2} ×ˢ {j}) =
      ((π.prod volume) (completes e))⁻¹ * (∑ i, π {(k+2,i)} * (e i : ℝ≥0∞)) * β {j} := by
  rw [Measure.prod_prod,post_level π e (k+1)]

end LeanQueueingTheory.Queue.PhaseDepartures
