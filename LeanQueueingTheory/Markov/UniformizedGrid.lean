import LeanQueueingTheory.Markov.UniformizedKernel

/-! # The Markov property of a uniformized sample path

On each deterministic time grid, the probability of a sequence of state
observations is the iterated integral of the Poissonized transition kernels.
The same infinite stream of random maps is consumed across all intervals.
-/
namespace LeanQueueingTheory.Markov.Uniformization
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability LeanQueueingTheory.ContinuousTime
open IidSequence RandomMapChain
open scoped ENNReal NNReal
variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

private theorem shuffle {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun z : (A × B) × C => ((z.1.1,z.2),z.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  exact (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ρ ν)).comp
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))).comp (measurePreserving_prodAssoc μ ν ρ))

private def useMaps (i : E) (z : ℕ × Maps E) := (state z.1 i z.2, suffix z.1 z.2)

private theorem measurable_useMaps (i : E) : Measurable (useMaps i) :=
  measurable_from_prod_countable_right (fun n => (measurable_state n i).prodMk (measurable_suffix n))

private theorem useMaps_law (K : Kernel E E) [IsMarkovKernel K] (ν : Measure ℕ) [IsProbabilityMeasure ν] (i : E) :
    MeasurePreserving (useMaps i) (ν.prod (law K)) ((mix K ν i).prod (law K)) := by
  refine ⟨measurable_useMaps i,Measure.ext_prod (fun {A B} hA hB => ?_)⟩
  rw [Measure.map_apply (measurable_useMaps i) (hA.prod hB), Measure.prod_apply ((measurable_useMaps i) (hA.prod hB)),
    Measure.prod_prod, mix_apply _ _ _ hA, ← lintegral_mul_const _ Measurable.of_discrete]
  apply lintegral_congr
  intro n
  calc
    _ = (((K^n) i).prod (law K)) (A ×ˢ B) := (state_tail K n i).measure_eq (hA.prod hB)
    _ = _ := Measure.prod_prod _ _

abbrev GridInput (E : Type*) := (ℕ → ℕ) × Maps E

private def advance (i : E) (z : GridInput E) : E × GridInput E :=
  (state (z.1 0) i z.2, suffix 1 z.1, suffix (z.1 0) z.2)

private theorem measurable_advance (i : E) : Measurable (advance i) := by
  have hm : Measurable (fun z : GridInput E => useMaps i (z.1 0,z.2)) :=
    (measurable_useMaps i).comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
  exact hm.fst.prodMk (((measurable_suffix 1).comp measurable_fst).prodMk hm.snd)

private noncomputable abbrev gridLaw (K : Kernel E E) (μ : ℕ → Measure ℕ) :=
  (Measure.infinitePi μ).prod (law K)

private theorem advance_law (K : Kernel E E) [IsMarkovKernel K]
    (μ : ℕ → Measure ℕ) [∀ j, IsProbabilityMeasure (μ j)] (i : E) :
    MeasurePreserving (advance i) (gridLaw K μ) ((mix K (μ 0) i).prod (gridLaw K (fun j => μ (1+j)))) := by
  let Q := Measure.infinitePi (fun j => μ (1+j))
  let M := law K
  let R := mix K (μ 0) i
  have head := (head_tail_law_family μ).measurePreserving ((measurable_pi_apply 0).prodMk (measurable_suffix 1))
  exact (measurePreserving_prodAssoc R Q M).comp ((shuffle R M Q).comp
    (((useMaps_law K (μ 0) i).prod (MeasurePreserving.id Q)).comp
      ((shuffle (μ 0) Q M).comp (head.prod (MeasurePreserving.id M)))))

/-- Observation sets are ordered chronologically. The first is checked after
the first duration, with the initial state specified separately. -/
private def event : List (Set E) → E → Set (GridInput E)
  | [], _ => univ
  | A :: tail, i => {z | (advance i z).1 ∈ A ∧ (advance i z).2 ∈ event tail (advance i z).1}

private theorem measurable_event (As : List (Set E)) (i : E) : MeasurableSet (event As i) := by
  induction As generalizing i with
  | nil => exact .univ
  | cons A tail ih =>
    have hm : MeasurableSet {z : E × GridInput E | z.2 ∈ event tail z.1} :=
      measurableSet_setOfPred.mpr (measurable_from_prod_countable_right (fun j => measurableSet_setOfPred.mp (ih j)))
    exact ((measurable_advance i).fst (.of_discrete : MeasurableSet A)).inter ((measurable_advance i) hm)

noncomputable def cylinderProbability (K : Kernel E E) (μ : ℕ → Measure ℕ) (i : E) : List (Set E) → ℝ≥0∞
  | [] => 1
  | A :: tail => ∫⁻ j in A, cylinderProbability K (fun k => μ (1+k)) j tail ∂mix K (μ 0) i

private theorem grid_probability (K : Kernel E E) [IsMarkovKernel K] (As : List (Set E))
    (μ : ℕ → Measure ℕ) [∀ j, IsProbabilityMeasure (μ j)] (i : E) :
    gridLaw K μ (event As i) = cylinderProbability K μ i As := by
  induction As generalizing μ i with
  | nil => exact measure_univ
  | cons A tail ih =>
    let ν := fun j => μ (1+j)
    let F := {z : E × GridInput E | z.1 ∈ A ∧ z.2 ∈ event tail z.1}
    have hm : MeasurableSet F := (measurable_fst (.of_discrete : MeasurableSet A)).inter
      (measurableSet_setOfPred.mpr (measurable_from_prod_countable_right (fun j => measurableSet_setOfPred.mp (measurable_event tail j))))
    calc
      _ = ((mix K (μ 0) i).prod (gridLaw K ν)) F := (advance_law K μ i).hasLaw.measure_eq hm
      _ = ∫⁻ j, A.indicator (fun j => cylinderProbability K ν j tail) j ∂mix K (μ 0) i := by
        rw [Measure.prod_apply hm]
        apply lintegral_congr
        intro j
        by_cases hj : j ∈ A
        · have he : Prod.mk j ⁻¹' F = event tail j := by ext; simp [F,hj]
          rw [he,Set.indicator_of_mem hj,ih]
        · have he : Prod.mk j ⁻¹' F = ∅ := by ext; simp [F,hj]
          rw [he,measure_empty,Set.indicator_of_notMem hj]
      _ = _ := lintegral_indicator .of_discrete _

private def valuesEvent (As : List (Set E)) (f : ℕ → E) : Prop :=
  ∀ j (h : j < As.length), f j ∈ As[j]

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
private theorem event_iff (As : List (Set E)) (i : E) (z : GridInput E) :
    z ∈ event As i ↔ valuesEvent As (fun j => state (∑ k ∈ Finset.range (j+1), z.1 k) i z.2) := by
  induction As generalizing i z with
  | nil => simp [event,valuesEvent]
  | cons A tail ih =>
    change (state (z.1 0) i z.2 ∈ A ∧ _ ∈ event tail _) ↔ _
    rw [ih]
    have shift (j : ℕ) :
        state (∑ k ∈ Finset.range (j+1+1), z.1 k) i z.2 =
          state (∑ k ∈ Finset.range (j+1), (advance i z).2.1 k) (advance i z).1 (advance i z).2.2 := by
      rw [Finset.sum_range_succ' (f := z.1) (n := j+1), add_comm _ (z.1 0),state_add]
      simp only [advance,suffix,Nat.add_comm 1]
    constructor
    · rintro ⟨h0,ht⟩ (_ | j) hj
      · exact (by simpa using h0 : state (∑ k ∈ Finset.range 1, z.1 k) i z.2 ∈ A)
      · have hj' : j < tail.length := by simpa using hj
        change state (∑ k ∈ Finset.range (j+1+1), z.1 k) i z.2 ∈ tail[j]
        rw [shift]
        exact ht j (by simpa using hj)
    · intro h
      constructor
      · have h0 : state (∑ k ∈ Finset.range 1, z.1 k) i z.2 ∈ A := h 0 (by simp)
        simpa using h0
      · intro j hj
        change state (∑ k ∈ Finset.range (j+1), (advance i z).2.1 k) (advance i z).1 (advance i z).2.2 ∈ tail[j]
        rw [← shift]
        exact h (j+1) (by simpa using hj)

/-- All finite chronological observation events of the actual path are given
by successive applications of the transition kernel for each elapsed interval. -/
theorem path_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (K : Kernel E E) [IsMarkovKernel K] {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0} (hN : IsPoissonProcess N c P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0) (i : E) (As : List (Set E)) :
    (P.prod (law K)) {z | ∀ j (h : j < As.length), path N i (t (j+1)) z ∈ As[j]} =
      cylinderProbability K (fun j => Poisson.countLaw c (t (j+1) - t j)) i As := by
  let Δ := fun (j : ℕ) w => N (t (j+1)) w - N (t j) w
  let μ := fun j => Poisson.countLaw c (t (j+1) - t j)
  have hm j : Measurable (Δ j) := (hN.measurable _).sub (hN.measurable _)
  have lawΔ (j : ℕ) : HasLaw (Δ j) (μ j) P := hN.increment_law _ _ (ht (Nat.le_succ j))
  have hΔ := (hN.independent_increments.nat ht).hasLaw_infinitePi lawΔ (measurable_pi_iff.mpr hm).aemeasurable
  have mp := (hΔ.measurePreserving (measurable_pi_iff.mpr hm)).prod (MeasurePreserving.id (law K))
  have telescope (w : Ω) (n : ℕ) : ∑ k ∈ Finset.range n, Δ k w = N (t n) w := by
    induction n with
    | zero => simp [ht0,hN.zero]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      exact Nat.add_sub_of_le (hN.monotone w (ht (Nat.le_succ n)))
  rw [← grid_probability K As μ i]
  convert mp.hasLaw.measure_eq (p := fun z => z ∈ event As i) (measurable_event As i) using 2
  ext z
  rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,event_iff]
  change (∀ j (h : j < As.length), path N i (t (j+1)) z ∈ As[j]) ↔
    ∀ j (h : j < As.length), state (∑ k ∈ Finset.range (j+1), Δ k z.1) i z.2 ∈ As[j]
  simp only [telescope,path]
  all_goals rfl

end LeanQueueingTheory.Markov.Uniformization
