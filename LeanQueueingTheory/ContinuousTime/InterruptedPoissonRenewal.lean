import LeanQueueingTheory.ContinuousTime.InterruptedPoissonClock
import LeanQueueingTheory.Probability.RegenerativeSequence

/-! # Regeneration at actual accepted arrivals of an interrupted Poisson stream

The simulation runs on a single pair of infinite streams. Each accepted arrival
consumes exactly the proposals examined since the previous one. The unused
gaps and marks have their original joint law independently of the elapsed time.
-/
namespace LeanQueueingTheory.ContinuousTime.InterruptedPoisson.Rates
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability Exponential IidSequence PoissonArrival
open scoped ENNReal NNReal

abbrev Input := Gaps × (ℕ → Fin 3)
noncomputable abbrev inputLaw (r : Rates) := (gapLaw r.total).prod r.marks

noncomputable def elapsed (w : Input) := prefixTime (firstHit w.2 + 1) w.1
noncomputable def remaining (w : Input) : Input :=
  (suffix (firstHit w.2 + 1) w.1, suffix (firstHit w.2 + 1) w.2)

@[fun_prop] theorem measurable_elapsed : Measurable elapsed := by
  have h : Measurable (fun z : ℕ × Gaps => prefixTime (z.1+1) z.2) :=
    measurable_from_prod_countable_right (fun n => measurable_prefixTime (n+1))
  exact h.comp ((measurable_firstHit.comp measurable_snd).prodMk measurable_fst)

@[fun_prop] theorem measurable_remaining : Measurable remaining := by
  have h (n : ℕ) : Measurable (fun w : Input => (suffix (n+1) w.1, suffix (n+1) w.2)) :=
    ((measurable_suffix _).comp measurable_fst).prodMk ((measurable_suffix _).comp measurable_snd)
  have hm : Measurable (fun z : ℕ × Input => (suffix (z.1+1) z.2.1, suffix (z.1+1) z.2.2)) :=
    measurable_from_prod_countable_right h
  exact hm.comp ((measurable_firstHit.comp measurable_snd).prodMk measurable_id)

variable (r : Rates)

theorem elapsed_law : HasLaw elapsed (Hyperexponential.law r.mixture) r.inputLaw := by
  let := isProbabilityMeasure_expMeasure r.total_pos
  let : IsProbabilityMeasure (gapLaw r.total) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let c : ℝ≥0 := ⟨r.total,r.total_pos.le⟩
  obtain ⟨e, hm, hf, he, hl⟩ := Poisson.canonical_count_stream c r.total_pos
  have law := r.first_arrival_law (gapLaw r.total) e hm hf (isPoissonProcess (r := c) r.total_pos e hm he hf hl)
  apply law.congr
  filter_upwards [(measurePreserving_fst (μ := gapLaw r.total) (ν := r.marks)).quasiMeasurePreserving.tendsto_ae.eventually he] with w hw
  exact (hw (firstHit w.2)).symm

private theorem split_measure {S : Type*} [MeasurableSpace S] (P : Measure S) (k : S → ℕ)
    (hk : Measurable k) {E : Set S} (hE : MeasurableSet E) :
    P E = ∑' n, P (E ∩ k ⁻¹' {n}) := by
  have he : E = ⋃ n, (E ∩ k ⁻¹' {n}) := by ext w; simp
  rw [he, measure_iUnion]
  · congr! 1 with n
    rw [← he]
  · intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (hi.2.symm.trans hj.2))
  · exact fun n => hE.inter (hk (measurableSet_singleton n))

/-- Both unused streams jointly restart independently of the observed gap. -/
theorem regeneration :
    HasLaw (fun w => (elapsed w,remaining w)) ((Hyperexponential.law r.mixture).prod r.inputLaw) r.inputLaw := by
  let G := gapLaw r.total
  let M := r.marks
  let P := G.prod M
  let := isProbabilityMeasure_expMeasure r.total_pos
  let : IsProbabilityMeasure G := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let K := fun w : Input => firstHit w.2
  have hK : Measurable K := measurable_firstHit.comp measurable_snd
  let Y := fun w : Input => (elapsed w,remaining w)
  have hY : Measurable Y := measurable_elapsed.prodMk measurable_remaining
  refine ⟨hY.aemeasurable, Measure.ext_prod₃ (fun {A B C} hA hB hC => ?_)⟩
  let E := Y ⁻¹' (A ×ˢ B ×ˢ C)
  let D := elapsed ⁻¹' A
  have hE := hY (hA.prod (hB.prod hC))
  have hD := measurable_elapsed hA
  have slice (n : ℕ) : P (E ∩ K ⁻¹' {n}) = P (D ∩ K ⁻¹' {n}) * (G B * M C) := by
    let F := prefixTime (n+1) ⁻¹' A
    let H := firstHit ⁻¹' {n}
    have he : E ∩ K ⁻¹' {n} = (F ∩ suffix (n+1) ⁻¹' B) ×ˢ (H ∩ suffix (n+1) ⁻¹' C) := by
      ext w
      change ((elapsed w ∈ A ∧ (remaining w).1 ∈ B ∧ (remaining w).2 ∈ C) ∧ firstHit w.2 = n) ↔ _
      by_cases hn : firstHit w.2 = n <;> simp [elapsed,remaining,F,H,hn]
      tauto
    have hd : D ∩ K ⁻¹' {n} = F ×ˢ H := by
      ext w
      change (elapsed w ∈ A ∧ firstHit w.2 = n) ↔ _
      by_cases hn : firstHit w.2 = n <;> simp [elapsed,F,H,hn]
    have hg : G (F ∩ suffix (n+1) ⁻¹' B) = G F * G B := by
      have law := prefix_law r.total_pos (n+1)
      calc
        _ = (G.map (prefixTime (n+1)) |>.prod G) (A ×ˢ B) := law.measure_eq (hA.prod hB)
        _ = _ := by rw [Measure.prod_prod, Measure.map_apply (measurable_prefixTime _) hA]
    rw [he, hd, Measure.prod_prod, Measure.prod_prod, hg, r.firstHit_indep_suffix n C hC]
    ac_rfl
  have h1 : P D = Hyperexponential.law r.mixture A := r.elapsed_law.measure_eq hA
  change P.map Y (A ×ˢ B ×ˢ C) = ((Hyperexponential.law r.mixture).prod P) (A ×ˢ B ×ˢ C)
  rw [Measure.map_apply hY (hA.prod (hB.prod hC)), Measure.prod_prod]
  change P E = _ * P (B ×ˢ C)
  rw [← h1, split_measure P K hK hE, split_measure P K hK hD, ← ENNReal.tsum_mul_right, Measure.prod_prod]
  exact tsum_congr slice

/-- The real waiting times between successive accepted ON-state arrivals. -/
noncomputable def interarrivals := RegenerativeSequence.observations elapsed remaining

/-- The entire sequence of IPP intervals has iid two-phase hyperexponential law. -/
theorem interarrivals_law :
    HasLaw interarrivals (Measure.infinitePi (fun _ : ℕ => Hyperexponential.law r.mixture)) r.inputLaw := by
  let := isProbabilityMeasure_expMeasure r.total_pos
  let : IsProbabilityMeasure (gapLaw r.total) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  exact RegenerativeSequence.iid_law _ _ _ _ measurable_elapsed measurable_remaining r.regeneration

/-- Conversely, any iid sequence with the given nondegenerate two-rate law
has the same joint distribution as the accepted interarrivals of the marked
IPP with the reverse rates of equations (2.2.45)–(2.2.47). -/
theorem realization_of_iid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (d : Hyperexponential.Parameters Bool) (hp : 0 < (d.weight true : ℝ))
    (hq : (d.weight true : ℝ) < 1) (hu : d.rate false < d.rate true)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, HasLaw (X i) (Hyperexponential.law d) P) (hi : iIndepFun X P) :
    let s := ofMixture (d.weight true) (d.rate true) (d.rate false) hp hq (d.rate_pos false) hu
    P.map (fun w i => X i w) = s.inputLaw.map interarrivals := by
  intro s
  obtain ⟨hf,hs,hw⟩ := ofMixture_parameters hp hq (d.rate_pos false) hu
  change s.fast = d.rate true at hf
  change s.slow = d.rate false at hs
  change s.weight = (d.weight true : ℝ) at hw
  have norm := congrArg (fun x : ℝ≥0 => (x : ℝ)) d.normalized
  simp only [Fintype.sum_bool,NNReal.coe_add,NNReal.coe_one] at norm
  have hm : Hyperexponential.law s.mixture = Hyperexponential.law d := by
    unfold Hyperexponential.law
    congr 1
    funext b
    have hrate : s.mixture.rate b = d.rate b := by cases b <;> assumption
    have hweight : s.mixture.weight b = d.weight b := by
      apply NNReal.eq
      cases b
      · change 1-s.weight = _
        linarith
      · exact hw
    rw [hrate, hweight]
  rw [(hi.hasLaw_infinitePi hX (aemeasurable_pi_iff.mpr (fun i => (hX i).aemeasurable))).map_eq,
    s.interarrivals_law.map_eq, hm]

end LeanQueueingTheory.ContinuousTime.InterruptedPoisson.Rates
