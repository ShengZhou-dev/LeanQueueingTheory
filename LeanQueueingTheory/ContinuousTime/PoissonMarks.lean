import LeanQueueingTheory.Probability.BernoulliBlocks
import LeanQueueingTheory.ContinuousTime.PoissonRouting

/-! # Pathwise independent marking of a Poisson stream

The nth event consumes the nth Bernoulli mark. Conditional on the whole
clock path, counts in disjoint index blocks have product binomial law.
This verifies the routing hypothesis for an explicit construction.
-/
namespace LeanQueueingTheory.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability BernoulliBlocks IidSequence
open scoped NNReal ENNReal

theorem IsPoissonProcess.pullback {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} {Q : Measure Θ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {N : CountPath Ω} {r : ℝ≥0} (h : IsPoissonProcess N r P) {f : Θ → Ω} (hf : MeasurePreserving f Q P) :
    IsPoissonProcess (fun t z => N t (f z)) r Q := by
  refine ⟨fun t => (h.measurable t).comp hf.measurable,fun z => h.zero (f z),fun z => h.monotone (f z),
    fun z => h.rightContinuous (f z),fun a b hab => (h.increment_law a b hab).comp hf.hasLaw,?_⟩
  intro k t ht
  let D := fun (i : Fin k) w => N (t i.succ) w - N (t i.castSucc) w
  have hl (i : Fin k) : HasLaw (D i) (Poisson.countLaw r (t i.succ-t i.castSucc)) P :=
    h.increment_law _ _ (ht i.castSucc_le_succ)
  apply (iIndepFun_iff_hasLaw_pi_pi (fun i => (hl i).comp hf.hasLaw)).mpr
  exact ((h.independent_increments k t ht).hasLaw_pi hl).comp hf.hasLaw

namespace MarkedPoisson
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (N : CountPath Ω)

def accepted (t : ℝ≥0) (z : Ω × (ℕ → Bool)) := tally (N t z.1) z.2
def rejected (t : ℝ≥0) (z : Ω × (ℕ → Bool)) := N t z.1 - accepted N t z

theorem measurable_accepted (hm : ∀ t, Measurable (N t)) (t : ℝ≥0) : Measurable (accepted N t) := by
  have h : Measurable (fun z : ℕ × (ℕ → Bool) => tally z.1 z.2) :=
    measurable_from_prod_countable_right measurable_tally
  exact h.comp (((hm t).comp measurable_fst).prodMk measurable_snd)

private theorem diff (w : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    tally b w - tally a w = tally (b-a) (suffix a w) := by
  conv_lhs => lhs; rw [show b = a+(b-a) by omega,tally_add]
  omega

omit [IsProbabilityMeasure P] in
/-- Routing conditional masses derived by exposing the actual iid marks. -/
theorem routing (p : unitInterval) (hm : ∀ t, Measurable (N t)) (hmono : ∀ w, Monotone (fun t => N t w)) :
    IndependentRouting (P.prod (law p)) p (fun t z => N t z.1) (accepted N) := by
  intro k t ht n a
  let G := gridCounts N t ⁻¹' {n}
  let F := (gridCounts (fun t (z : Ω × (ℕ → Bool)) => N t z.1) t ⁻¹' {n}) ∩
    (gridCounts (accepted N) t ⁻¹' {a})
  have hG := (measurable_grid t hm) (measurableSet_singleton n)
  have hF : MeasurableSet F := ((measurable_grid t (fun u => (hm u).comp measurable_fst)) (measurableSet_singleton n)).inter
    ((measurable_grid t (measurable_accepted N hm)) (measurableSet_singleton a))
  let c := ∏ j, binomial (n j) p {a j}
  have sectionMass (w : Ω) : law p (Prod.mk w ⁻¹' F) = G.indicator (fun _ => c) w := by
    by_cases hw : w ∈ G
    · rw [Set.indicator_of_mem hw]
      let u j := N (t j) w
      have hu : Monotone u := (hmono w).comp ht
      have he : Prod.mk w ⁻¹' F = {v | ∀ j : Fin k, tally (u j.succ-u j.castSucc) (suffix (u j.castSucc) v) = a j} := by
        ext v
        change (gridCounts N t w = n ∧ gridCounts (accepted N) t (w,v) = a) ↔ _
        rw [and_iff_right (show gridCounts N t w = n from hw),funext_iff]
        apply forall_congr'
        intro j
        change tally (u j.succ) v - tally (u j.castSucc) v = a j ↔ _
        rw [diff _ (hu j.castSucc_le_succ)]
      rw [he,block_masses p u hu]
      exact Finset.prod_congr rfl (fun j _ => congrArg (fun l => binomial l p {a j}) (congrFun (show gridCounts N t w = n from hw) j))
    · rw [Set.indicator_of_notMem hw]
      have he : Prod.mk w ⁻¹' F = ∅ := by
        ext v
        change (gridCounts N t w = n ∧ _) ↔ False
        exact iff_false_intro (fun h => hw h.1)
      rw [he,measure_empty]
  have hg : (P.prod (law p)) (gridCounts (fun t (z : Ω × (ℕ → Bool)) => N t z.1) t ⁻¹' {n}) = P G :=
    measurePreserving_fst.hasLaw.measure_eq hG
  rw [hg,Measure.prod_apply hF]
  simp_rw [sectionMass]
  rw [lintegral_indicator hG, setLIntegral_const,mul_comm]

theorem processes {r : ℝ≥0} (p : unitInterval) (hN : IsPoissonProcess N r P) :
    IsPoissonProcess (accepted N) (Poisson.keptRate r p) (P.prod (law p)) ∧
      IsPoissonProcess (rejected N) (Poisson.discardedRate r p) (P.prod (law p)) := by
  have hA := measurable_accepted N hN.measurable
  have mh (z : Ω × (ℕ → Bool)) : Monotone (fun t => accepted N t z) := (tally_mono z.2).comp (hN.monotone z.1)
  apply poisson_routing (hN.pullback (measurePreserving_fst (ν := law p))) hA
    (fun t => ((hN.measurable t).comp measurable_fst).sub (hA t)) mh
  · intro z a b hab
    have hn : N a z.1 ≤ N b z.1 := hN.monotone z.1 hab
    have hsub := diff z.2 hn
    have hle := tally_le (N b z.1-N a z.1) (suffix (N a z.1) z.2)
    change N a z.1 - tally (N a z.1) z.2 ≤ N b z.1-tally (N b z.1) z.2
    omega
  · intro t z
    change N t z.1 = tally (N t z.1) z.2 + (N t z.1 - tally (N t z.1) z.2)
    exact (Nat.add_sub_of_le (tally_le _ _)).symm
  · exact routing N p hN.measurable hN.monotone

end MarkedPoisson
end LeanQueueingTheory.ContinuousTime
