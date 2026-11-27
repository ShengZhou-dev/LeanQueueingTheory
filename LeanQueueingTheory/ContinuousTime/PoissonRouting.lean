import LeanQueueingTheory.Probability.PoissonThinning
import LeanQueueingTheory.ContinuousTime.PoissonProcess

/-! # Poisson routing on time grids (theorem 2.2)

Given totals in disjoint intervals, independent per-event routing to a tagged
destination gives independent binomial allocations. The input hypothesis below
states this marking rule on atoms, which also handles zero-probability totals.
The output Poisson increment laws and their independence follow from it.
-/
namespace LeanQueueingTheory.ContinuousTime
open MeasureTheory ProbabilityTheory Set Filter
open LeanQueueingTheory.Probability.Poisson
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
abbrev CountPath (Ω : Type*) := ℝ≥0 → Ω → ℕ

def gridCounts {k : ℕ} (N : CountPath Ω) (τ : Fin (k+1) → ℝ≥0) (ω : Ω) (j : Fin k) :=
  N (τ j.succ) ω - N (τ j.castSucc) ω

/-- The joint event specifies input totals and selected counts. Conditional on the
totals, each interval uses the Bernoulli subset law of Mathlib's binomial measure. -/
def IndependentRouting (P : Measure Ω) (p : unitInterval) (N A : CountPath Ω) : Prop :=
  ∀ k (τ : Fin (k+1) → ℝ≥0), Monotone τ → ∀ n a : Fin k → ℕ,
    P ((gridCounts N τ ⁻¹' {n}) ∩ (gridCounts A τ ⁻¹' {a})) =
      P (gridCounts N τ ⁻¹' {n}) * ∏ j, binomial (n j) p {a j}

theorem measurable_grid {k : ℕ} (τ : Fin (k+1) → ℝ≥0) {N : CountPath Ω}
    (h : ∀ t, Measurable (N t)) : Measurable (gridCounts N τ) :=
  measurable_pi_iff.mpr (fun _ => (h _).sub (h _))

omit [IsProbabilityMeasure P] in
/-- Joint grid law of the selected and complementary processes. -/
theorem split_grid_law {N A B : CountPath Ω} {r : ℝ≥0} {p : unitInterval}
    (hN : IsPoissonProcess N r P) (hA : ∀ t, Measurable (A t)) (hB : ∀ t, Measurable (B t))
    (ma : ∀ ω, Monotone (fun t => A t ω)) (mb : ∀ ω, Monotone (fun t => B t ω))
    (hsum : ∀ t ω, N t ω = A t ω + B t ω) (hr : IndependentRouting P p N A)
    {k : ℕ} (τ : Fin (k+1) → ℝ≥0) (ht : Monotone τ) :
    let rate := fun j : Fin k => r * (τ j.succ - τ j.castSucc)
    HasLaw (fun ω j => (gridCounts A τ ω j, gridCounts B τ ω j))
      (Measure.pi (fun j => (poissonMeasure (keptRate (rate j) p)).prod
        (poissonMeasure (discardedRate (rate j) p)))) P := by
  intro rate
  have ho (j : Fin k) := ht j.castSucc_le_succ
  have hj := (hN.independent_increments k τ ht).hasLaw_pi
    (fun j => hN.increment_law _ _ (ho j))
  have hm : Measurable (fun ω (j : Fin k) => (gridCounts A τ ω j, gridCounts B τ ω j)) :=
    measurable_pi_iff.mpr (fun j => ((measurable_pi_apply j).comp (measurable_grid τ hA)).prodMk
      ((measurable_pi_apply j).comp (measurable_grid τ hB)))
  refine ⟨hm.aemeasurable, Measure.ext_of_singleton fun z => ?_⟩
  let n := fun j => (z j).1 + (z j).2
  let a := fun j => (z j).1
  have hi (ω : Ω) (j : Fin k) : gridCounts N τ ω j = gridCounts A τ ω j + gridCounts B τ ω j := by
    simp only [gridCounts, hsum]
    have ha : A (τ j.castSucc) ω ≤ A (τ j.succ) ω := ma ω (ho j)
    have hb : B (τ j.castSucc) ω ≤ B (τ j.succ) ω := mb ω (ho j)
    omega
  have he : (fun ω j => (gridCounts A τ ω j, gridCounts B τ ω j)) ⁻¹' {z} =
      gridCounts N τ ⁻¹' {n} ∩ gridCounts A τ ⁻¹' {a} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff]
    constructor
    · rintro rfl
      exact ⟨funext (hi ω), rfl⟩
    · rintro ⟨hn, ha⟩
      funext j
      have hn' := congrFun hn j
      have ha' := congrFun ha j
      dsimp [n, a] at hn' ha'
      exact Prod.ext ha' (by have := hi ω j; omega)
  have htot : P (gridCounts N τ ⁻¹' {n}) = ∏ j, poissonMeasure (rate j) {n j} := by
    rw [← Measure.map_apply (measurable_grid τ hN.measurable) (measurableSet_singleton _)]
    change (P.map (fun ω j => N (τ j.succ) ω - N (τ j.castSucc) ω)) {n} = _
    rw [hj.map_eq, Measure.pi_singleton]
    rfl
  rw [Measure.map_apply hm (measurableSet_singleton _), he, hr _ τ ht n a, htot,
    Measure.pi_singleton, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rcases h : z j with ⟨u,v⟩
  simp only [n, a, h, ← singleton_prod_singleton, Measure.prod_prod]
  rw [mul_comm, poisson_binomial_split_mass]

theorem process_of_grid {X : CountPath Ω} {r : ℝ≥0}
    (hm : ∀ t, Measurable (X t)) (hz : ∀ ω, X 0 ω = 0) (hmono : ∀ ω, Monotone (fun t => X t ω))
    (hc : ∀ ω t, ContinuousWithinAt (fun u => X u ω) (Ici t) t)
    (hgrid : ∀ k (τ : Fin (k+1) → ℝ≥0), Monotone τ →
      HasLaw (gridCounts X τ) (Measure.pi (fun j : Fin k =>
        poissonMeasure (r * (τ j.succ - τ j.castSucc)))) P) : IsPoissonProcess X r P := by
  refine ⟨hm, hz, hmono, hc, ?_, ?_⟩
  · intro s t hst
    let τ : Fin 2 → ℝ≥0 := Fin.cases s (fun _ => t)
    have ht : Monotone τ := Fin.monotone_iff_le_succ.mpr (fun i => by fin_cases i; exact hst)
    exact (measurePreserving_eval _ (0 : Fin 1)).hasLaw.fun_comp (hgrid 1 τ ht)
  · intro k τ ht
    have hg := hgrid k τ ht
    have hcoord (j : Fin k) := (measurePreserving_eval _ j).hasLaw.fun_comp hg
    exact (iIndepFun_iff_hasLaw_pi_pi hcoord).mpr hg

private theorem project_grid {k : ℕ} (μ : Fin k → Measure (ℕ × ℕ)) (ν : Fin k → Measure ℕ)
    [∀ j, IsProbabilityMeasure (μ j)] (f : ℕ × ℕ → ℕ)
    (hf : ∀ j, HasLaw f (ν j) (μ j)) :
    HasLaw (fun v : Fin k → ℕ × ℕ => fun j => f (v j)) (Measure.pi ν) (Measure.pi μ) := by
  apply (iIndepFun_pi (fun j => (hf j).aemeasurable)).hasLaw_pi
  exact fun j => (hf j).fun_comp (measurePreserving_eval μ j).hasLaw

/-- Course theorem 2.2, applied to any tagged class of a finite routing table.
Both the class and its complement are Poisson processes, including the endpoints
p = 0 and p = 1. Their joint increment law is given by split_grid_law. -/
theorem poisson_routing {N A B : CountPath Ω} {r : ℝ≥0} {p : unitInterval}
    (hN : IsPoissonProcess N r P) (hA : ∀ t, Measurable (A t)) (hB : ∀ t, Measurable (B t))
    (ma : ∀ ω, Monotone (fun t => A t ω)) (mb : ∀ ω, Monotone (fun t => B t ω))
    (hsum : ∀ t ω, N t ω = A t ω + B t ω) (hr : IndependentRouting P p N A) :
    IsPoissonProcess A (keptRate r p) P ∧ IsPoissonProcess B (discardedRate r p) P := by
  have hz (ω : Ω) : A 0 ω = 0 ∧ B 0 ω = 0 := by
    have := hsum 0 ω
    rw [hN.zero] at this
    omega
  have hc (ω : Ω) (t : ℝ≥0) : ∀ᶠ u in 𝓝[Ici t] t, A u ω = A t ω ∧ B u ω = B t ω := by
    have h : Tendsto (fun u => N u ω) (𝓝[Ici t] t) (𝓝 (N t ω)) := hN.rightContinuous ω t
    rw [nhds_discrete, tendsto_pure] at h
    filter_upwards [h, self_mem_nhdsWithin] with u hu htu
    have ha : A t ω ≤ A u ω := ma ω htu
    have hb : B t ω ≤ B u ω := mb ω htu
    change N u ω = N t ω at hu
    rw [hsum, hsum] at hu
    omega
  have hg {k : ℕ} (τ : Fin (k+1) → ℝ≥0) (ht : Monotone τ) := split_grid_law hN hA hB ma mb hsum hr τ ht
  constructor
  · apply process_of_grid hA (fun ω => (hz ω).1) ma
    · exact fun ω t => tendsto_const_nhds.congr' ((hc ω t).mono fun _ hu => hu.1.symm)
    · intro k τ ht
      have h := hg τ ht
      apply HasLaw.fun_comp (Y := fun v : Fin k → ℕ × ℕ => fun j => (v j).1) _ h
      apply project_grid
      intro j
      let d := τ j.succ - τ j.castSucc
      have he : keptRate (r*d) p = keptRate r p * d := by
        apply NNReal.eq
        change ((r : ℝ) * (d : ℝ)) * (p : ℝ) = ((r : ℝ) * (p : ℝ)) * (d : ℝ)
        ring
      rw [← he]
      exact measurePreserving_fst.hasLaw
  · apply process_of_grid hB (fun ω => (hz ω).2) mb
    · exact fun ω t => tendsto_const_nhds.congr' ((hc ω t).mono fun _ hu => hu.2.symm)
    · intro k τ ht
      have h := hg τ ht
      apply HasLaw.fun_comp (Y := fun v : Fin k → ℕ × ℕ => fun j => (v j).2) _ h
      apply project_grid
      intro j
      let d := τ j.succ - τ j.castSucc
      have he : discardedRate (r*d) p = discardedRate r p * d := by
        apply NNReal.eq
        change ((r : ℝ) * (d : ℝ)) * (1 - (p : ℝ)) = ((r : ℝ) * (1 - (p : ℝ))) * (d : ℝ)
        ring
      rw [← he]
      exact measurePreserving_snd.hasLaw

end LeanQueueingTheory.ContinuousTime
