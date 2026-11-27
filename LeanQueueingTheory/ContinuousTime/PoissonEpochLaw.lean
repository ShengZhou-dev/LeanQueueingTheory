import LeanQueueingTheory.ContinuousTime.PoissonFromGaps
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Finset.Sort

/-! # Recovering independent exponential gaps from a Poisson counter

All Poisson processes of a given rate have the same law on the coordinate
sigma algebra of paths. On an epoch counter, a countable infimum over rational
observation times recovers each epoch measurably, including exact boundary hits.
-/
namespace LeanQueueingTheory.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability Exponential PoissonArrival
open scoped ENNReal NNReal

namespace IsPoissonProcess
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}

noncomputable def observationGrid (s : Finset ℝ≥0) : Fin (s.card+1) → ℝ≥0 :=
  Fin.cons 0 (fun i => (s.orderIsoOfFin rfl i).val)

theorem monotone_observationGrid (s : Finset ℝ≥0) : Monotone (observationGrid s) := by
  intro i j hij
  cases i using Fin.cases with
  | zero => exact zero_le
  | succ i =>
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j => exact (s.orderIsoOfFin rfl).monotone (Fin.succ_le_succ_iff.mp hij)

noncomputable def recover (s : Finset ℝ≥0) (v : Fin s.card → ℕ) (t : s) : ℕ :=
  Fin.partialSum v ((s.orderIsoOfFin rfl).symm t).succ

omit [IsProbabilityMeasure P] in
theorem recover_grid (h : IsPoissonProcess N r P) (s : Finset ℝ≥0) (w : Ω) :
    recover s (fun i => N (observationGrid s i.succ) w - N (observationGrid s i.castSucc) w) =
      s.restrict (fun u => N u w) := by
  let t := observationGrid s
  have hs (j : Fin (s.card+1)) :
      Fin.partialSum (fun i => N (t i.succ) w - N (t i.castSucc) w) j = N (t j) w := by
    induction j using Fin.inductionOn with
    | zero => simp [t,observationGrid,h.zero]
    | succ j ih =>
      rw [Fin.partialSum_succ,ih]
      exact Nat.add_sub_of_le (h.monotone w (monotone_observationGrid s (Fin.castSucc_le_succ j)))
  funext u
  simpa only [t,observationGrid,Fin.cons_succ,OrderIso.apply_symm_apply,recover,Finset.restrict_def]
    using hs ((s.orderIsoOfFin rfl).symm u).succ

private theorem finite_law (h : IsPoissonProcess N r P) (s : Finset ℝ≥0) :
    let t := observationGrid s
    let M := Measure.pi (fun i : Fin s.card => Poisson.countLaw r (t i.succ - t i.castSucc))
    HasLaw (fun w => s.restrict (fun u => N u w)) (M.map (recover s)) P := by
  intro t M
  let D := fun (i : Fin s.card) w => N (t i.succ) w - N (t i.castSucc) w
  have ht := monotone_observationGrid s
  have law (i : Fin s.card) : HasLaw (D i) (Poisson.countLaw r (t i.succ-t i.castSucc)) P :=
    h.increment_law _ _ (ht (Fin.castSucc_le_succ i))
  have joint := (iIndepFun_iff_hasLaw_pi_pi law).mp (h.independent_increments s.card t ht)
  have hm : Measurable (recover s) := measurable_of_countable _
  have hmap : HasLaw (recover s) (M.map (recover s)) M := ⟨hm.aemeasurable,rfl⟩
  apply (hmap.comp joint).congr
  apply Filter.Eventually.of_forall
  intro w
  exact (recover_grid h s w).symm

/-- The increment axioms uniquely determine the law of all observable counts. -/
theorem path_law_unique {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N' : ℝ≥0 → Ω' → ℕ} (h : IsPoissonProcess N r P) (k : IsPoissonProcess N' r Q) :
    P.map (fun w t => N t w) = Q.map (fun w t => N' t w) := by
  have hP := isProjectiveLimit_map (P := P) (measurable_pi_iff.mpr h.measurable).aemeasurable
  have hQ := isProjectiveLimit_map (P := Q) (measurable_pi_iff.mpr k.measurable).aemeasurable
  apply hP.unique
  intro s
  exact (hQ s).trans ((k.finite_law s).map_eq.trans (h.finite_law s).map_eq.symm)

end IsPoissonProcess

namespace Epochs

noncomputable def readTime (i : ℕ) (p : ℝ≥0 → ℕ) : ℝ :=
  (⨅ q : ℚ, if i < p (Real.toNNReal q) then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤).toReal

@[fun_prop] theorem measurable_readTime (i : ℕ) : Measurable (readTime i) := by
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iInf
  intro q
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const measurable_const

theorem readTime_count (e : Epochs) (h0 : e.count 0 = 0) (i : ℕ) :
    readTime i (fun t => e.count t) = e.time i := by
  have hn : 0 ≤ e.time i := ((e.count_le 0 i).mp (h0 ▸ Nat.zero_le i)).le
  let x : ℝ≥0 := ⟨e.time i,hn⟩
  let f := fun q : ℚ => if i < e.count (Real.toNNReal q : ℝ) then (Real.toNNReal q : ℝ≥0∞) else ⊤
  have he : (⨅ q, f q) = x := by
    apply le_antisymm
    · by_contra! hl
      obtain ⟨q,_,hqx,hq⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hl
      have hi : i < e.count (Real.toNNReal q : ℝ) := by
        apply lt_of_not_ge
        intro h
        have hh := (e.count_le _ _).mp h
        exact (not_lt_of_ge (ENNReal.coe_lt_coe.mp hqx).le) hh
      have hle := iInf_le f q
      simp only [f,if_pos hi] at hle
      exact hq.not_ge hle
    · apply le_iInf
      intro q
      unfold f
      split_ifs with h
      · apply ENNReal.coe_le_coe.mpr
        exact le_of_not_gt (fun hg => h.not_ge ((e.count_le _ _).mpr hg))
      · exact le_top
  change (⨅ q, f q).toReal = e.time i
  rw [he]
  rfl

/-- Almost surely, inversion of a positive-rate Poisson counter recovers
whether each indexed event has happened by a fixed time. -/
theorem readTime_gt_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hr : 0 < r) (h : IsPoissonProcess N r P) (t : ℝ≥0) :
    ∀ᵐ w ∂P, ∀ i, (t : ℝ) < readTime i (fun u => N u w) ↔ N t w ≤ i := by
  let := isProbabilityMeasure_expMeasure (show 0 < (r:ℝ) from hr)
  let : IsProbabilityMeasure (gapLaw r) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  obtain ⟨e,_,_,he⟩ := canonical_process r hr
  let A : Set (ℝ≥0 → ℕ) := {p | ∀ i : ℕ, (t:ℝ) < readTime i p ↔ p t ≤ i}
  have hA : MeasurableSet A := by
    unfold A
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (measurableSet_lt measurable_const (measurable_readTime i)).iff
      (measurableSet_le (measurable_pi_apply t) measurable_const))
  have hX := (measurable_pi_iff.mpr h.measurable).aemeasurable (μ := P)
  have hY := (measurable_pi_iff.mpr he.measurable).aemeasurable (μ := gapLaw r)
  apply (ae_map_iff hX hA).mp
  rw [h.path_law_unique he,ae_map_iff hY hA]
  exact ae_of_all _ (fun w i => by rw [readTime_count _ (he.zero w)]; exact ((e w).count_le t i).symm)

/-- Read the first waiting time from the origin, and later differences of successive epochs. -/
def gaps (e : Epochs) : ℕ → ℝ
  | 0 => e.time 0
  | n+1 => e.time (n+1)-e.time n

private noncomputable def readGaps (p : ℝ≥0 → ℕ) : ℕ → ℝ
  | 0 => readTime 0 p
  | n+1 => readTime (n+1) p-readTime n p

private theorem measurable_readGaps : Measurable readGaps := by
  apply measurable_pi_iff.mpr
  rintro (_ | n)
  · exact measurable_readTime 0
  · exact (measurable_readTime _).sub (measurable_readTime _)

private theorem readGaps_count (e : Epochs) (h0 : e.count 0 = 0) :
    readGaps (fun t => e.count t) = e.gaps := by
  funext n
  cases n <;> simp [readGaps,gaps,e.readTime_count h0]

/-- For any simple nonexplosive epoch stream with a positive-rate Poisson
counter, the actual successive waiting times have the infinite exponential
product law. No independence or distribution assumption on gaps is required. -/
theorem gaps_of_poisson {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → Epochs) {r : ℝ≥0} (hr : 0 < r)
    (h : IsPoissonProcess (fun t w => (e w).count t) r P) :
    HasLaw (fun w => (e w).gaps) (gapLaw r) P := by
  let := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  let : IsProbabilityMeasure (gapLaw r) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  obtain ⟨v,_,he,hv⟩ := canonical_process r hr
  let X := fun w (t : ℝ≥0) => (e w).count t
  let Y := fun w (t : ℝ≥0) => (v w).count t
  have hX : Measurable X := measurable_pi_iff.mpr h.measurable
  have hY : Measurable Y := measurable_pi_iff.mpr hv.measurable
  have hx : (fun w => (e w).gaps) = readGaps ∘ X := funext (fun w => ((e w).readGaps_count (h.zero w)).symm)
  have hy : (readGaps ∘ Y) =ᵐ[gapLaw r] id := by
    filter_upwards [he] with w hw
    rw [Function.comp_apply, readGaps_count _ (hv.zero w)]
    funext n
    cases n with
    | zero => simpa [gaps,prefixTime] using hw 0
    | succ n => simp [gaps,hw,prefixTime,Finset.sum_range_succ]
  rw [hx]
  refine ⟨(measurable_readGaps.comp hX).aemeasurable, ?_⟩
  rw [← Measure.map_map measurable_readGaps hX, h.path_law_unique hv,
    Measure.map_map measurable_readGaps hY, Measure.map_congr hy, Measure.map_id]

end Epochs
end LeanQueueingTheory.ContinuousTime
