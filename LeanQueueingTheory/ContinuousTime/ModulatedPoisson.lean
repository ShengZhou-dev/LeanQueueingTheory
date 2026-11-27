import LeanQueueingTheory.Markov.FiniteJumpRates
import LeanQueueingTheory.ContinuousTime.PoissonRouting

/-! # Finite-state Markov-modulated Poisson arrivals

An independent unit Poisson stream is observed at the integrated phase
intensity. Conditioning on the entire environment gives independent Poisson
counts on every time grid. Two phases give a switched Poisson process, and
zero intensity in one phase gives an interrupted Poisson process.
-/
namespace LeanQueueingTheory.ContinuousTime.ModulatedPoisson
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability LeanQueueingTheory.Markov
open scoped ENNReal NNReal

variable {E : Type*} [Fintype E] (rate : E → ℝ≥0)

private noncomputable def mass (x : ℝ → E) (a b : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (a : ℝ) b, (rate (x u) : ℝ≥0∞)

private theorem mass_le (x : ℝ → E) (a b : ℝ≥0) :
    mass rate x a b ≤ ((∑ i, rate i : ℝ≥0) : ℝ≥0∞) * (b-a : ℝ≥0) := by
  calc
    _ ≤ ∫⁻ _ in Ioc (a : ℝ) b, ((∑ i, rate i : ℝ≥0) : ℝ≥0∞) := lintegral_mono
      (fun _ => ENNReal.coe_le_coe.mpr (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)))
    _ = _ := by simp [Real.volume_Ioc, ENNReal.ofReal_sub _ a.coe_nonneg]

private theorem mass_ne_top (x : ℝ → E) (a b : ℝ≥0) : mass rate x a b ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (mass_le rate x a b)

/-- Integrated intensity over a physical time interval. -/
noncomputable def exposure (x : ℝ → E) (a b : ℝ≥0) : ℝ≥0 := (mass rate x a b).toNNReal

theorem exposure_add (x : ℝ → E) {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    exposure rate x a b + exposure rate x b c = exposure rate x a c := by
  have he : mass rate x a c = mass rate x a b + mass rate x b c := by
    unfold mass
    rw [← Ioc_union_Ioc_eq_Ioc (show (a : ℝ) ≤ b from hab) (show (b : ℝ) ≤ c from hbc),
      lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr (fun _ h k => k.1.not_ge h.2))]
  simp only [exposure,he,ENNReal.toNNReal_add (mass_ne_top rate x a b) (mass_ne_top rate x b c)]

theorem cumulative_mono (x : ℝ → E) : Monotone (exposure rate x 0) := by
  intro a b hab
  rw [← exposure_add rate x (show (0 : ℝ≥0) ≤ a from zero_le) hab]
  exact le_self_add

theorem exposure_diff (x : ℝ → E) {a b : ℝ≥0} (hab : a ≤ b) :
    exposure rate x 0 b - exposure rate x 0 a = exposure rate x a b := by
  rw [← exposure_add rate x (show (0 : ℝ≥0) ≤ a from zero_le) hab, add_tsub_cancel_left]

omit [Fintype E] in
theorem exposure_of_constant {x : ℝ → E} {a b : ℝ≥0} (v : ℝ≥0)
    (h : ∀ u ∈ Ioc (a : ℝ) b, rate (x u) = v) :
    exposure rate x a b = v*(b-a) := by
  have he : mass rate x a b = (v : ℝ≥0∞)*(b-a : ℝ≥0) := by
    unfold mass
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => (v : ℝ≥0∞)) (fun u hu => by rw [h u hu])]
    simp [Real.volume_Ioc, ENNReal.ofReal_sub _ a.coe_nonneg]
  simp [exposure,he, ENNReal.toNNReal_mul]

theorem cumulative_lipschitz (x : ℝ → E) : LipschitzWith (∑ i, rate i) (exposure rate x 0) := by
  let v := ∑ i, rate i
  have bound {a b : ℝ≥0} (hab : a ≤ b) : dist (exposure rate x 0 a) (exposure rate x 0 b) ≤
      (v : ℝ) * dist a b := by
    have hb : exposure rate x a b ≤ v*(b-a) := by
      have h := ENNReal.toNNReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (mass_le rate x a b)
      simpa only [v,exposure,ENNReal.toNNReal_mul,ENNReal.toNNReal_coe] using h
    change |(exposure rate x 0 a : ℝ) - exposure rate x 0 b| ≤ (v : ℝ)* |(a : ℝ)-b|
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show (exposure rate x 0 a : ℝ) ≤ exposure rate x 0 b from cumulative_mono rate x hab)),
      abs_sub_comm (a : ℝ),abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab)),
      ← NNReal.coe_sub (cumulative_mono rate x hab),exposure_diff rate x hab,← NNReal.coe_sub hab]
    exact_mod_cast hb
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rcases le_total a b with hab | hba
  · exact bound hab
  · simpa only [dist_comm] using bound hba

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem measurable_exposure (X : Θ × ℝ → E) (hm : Measurable X) (a b : ℝ≥0) :
    Measurable (fun w => exposure rate (fun u => X (w,u)) a b) := by
  have h : Measurable (fun z : Θ × ℝ => (rate (X z) : ℝ≥0∞)) :=
    (Measurable.of_discrete (f := fun i => (rate i : ℝ≥0∞))).comp hm
  exact ENNReal.measurable_toNNReal.comp (h.lintegral_prod_right' (ν := volume.restrict (Ioc (a : ℝ) b)))

noncomputable def counts (X : Θ × ℝ → E) (e : Ω → Epochs) (t : ℝ≥0) (z : Θ × Ω) :=
  (e z.2).count (exposure rate (fun u => X (z.1,u)) 0 t)

theorem measurable_counts (X : Θ × ℝ → E) (hm : Measurable X) (e : Ω → Epochs)
    (he : ∀ n, Measurable (fun w => (e w).time n)) (t : ℝ≥0) : Measurable (counts rate X e t) :=
  Epochs.measurable_count (fun n => (he n).comp measurable_snd)
    (NNReal.continuous_coe.measurable.comp ((measurable_exposure rate X hm 0 t).comp measurable_fst))

omit [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem path_properties (X : Θ × ℝ → E) (e : Ω → Epochs) (h0 : ∀ w, (e w).count 0 = 0) (z : Θ × Ω) :
    counts rate X e 0 z = 0 ∧ Monotone (fun t => counts rate X e t z) ∧
      ∀ t, ContinuousWithinAt (fun u => counts rate X e u z) (Ici t) t := by
  let x := fun u => X (z.1,u)
  let T := fun t : ℝ≥0 => (exposure rate x 0 t : ℝ)
  have cont : Continuous T := NNReal.continuous_coe.comp (cumulative_lipschitz rate x).continuous
  have mono : Monotone T := fun _ _ hab => cumulative_mono rate x hab
  refine ⟨?_,(e z.2).count_mono.comp mono,?_⟩
  · simp [counts,exposure,mass,h0]
  · intro t
    exact ((e z.2).count_right_continuous (T t)).comp cont.continuousWithinAt (fun _ hu => mono hu)

/-- Joint probabilities with any event about the modulator. This specifies
the conditional law of the entire arrival grid given the phase sample. -/
theorem joint_grid (P : Measure Θ) [IsProbabilityMeasure P] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (X : Θ × ℝ → E) (hm : Measurable X) (e : Ω → Epochs) (he : ∀ n, Measurable (fun w => (e w).time n))
    (hc : IsPoissonProcess (fun t w => (e w).count t) 1 Q) {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (ht : Monotone t) (k : Fin n → ℕ) {B : Set Θ} (hB : MeasurableSet B) :
    (P.prod Q) {z | z.1 ∈ B ∧ gridCounts (counts rate X e) t z = k} =
      ∫⁻ w in B, ∏ i : Fin n, poissonMeasure (exposure rate (fun u => X (w,u)) (t i.castSucc) (t i.succ)) {k i} ∂P := by
  let F := {z : Θ × Ω | z.1 ∈ B ∧ gridCounts (counts rate X e) t z = k}
  have hF : MeasurableSet F := (measurable_fst hB).inter
    (measurableSet_eq_fun (measurable_grid t (measurable_counts rate X hm e he)) measurable_const)
  rw [← lintegral_indicator hB, Measure.prod_apply hF]
  apply lintegral_congr
  intro w
  let x := fun u => X (w,u)
  let g := fun i => exposure rate x 0 (t i)
  have hg : Monotone g := (cumulative_mono rate x).comp ht
  by_cases hw : w ∈ B
  · rw [Set.indicator_of_mem hw]
    have eq : Prod.mk w ⁻¹' F = (gridCounts (fun t v => (e v).count t) g) ⁻¹' {k} := by
      ext v
      change (w ∈ B ∧ _) ↔ _
      exact and_iff_right hw
    have laws (i : Fin n) := hc.increment_law _ _ (hg (Fin.castSucc_le_succ i))
    have law := (iIndepFun_iff_hasLaw_pi_pi laws).mp (hc.independent_increments n g hg)
    calc
      _ = Q ((gridCounts (fun t v => (e v).count t) g) ⁻¹' {k}) := congrArg Q eq
      _ = _ := by
        have hh := law.measure_eq (p := fun v => v ∈ ({k} : Set (Fin n → ℕ))) (measurableSet_singleton k)
        change Q ((gridCounts (fun t v => (e v).count t) g) ⁻¹' {k}) = (Measure.pi (fun i : Fin n => Poisson.countLaw 1 (g i.succ - g i.castSucc))) {k} at hh
        rw [Measure.pi_singleton] at hh
        simpa only [Poisson.countLaw,one_mul,g,exposure_diff _ _ (ht (Fin.castSucc_le_succ _))] using hh
  · have eq : Prod.mk w ⁻¹' F = ∅ := by ext; simp [F,hw]
    rw [Set.indicator_of_notMem hw]
    exact (congrArg Q eq).trans measure_empty

/-- The actual finite-state modulator, sampled from the transition kernel
at the independent proposal clock with the prescribed jump rates. -/
noncomputable def phase (i : E) (clock : Ω → Epochs) (z : (Ω × RandomMapChain.Maps E) × ℝ) :=
  RandomMapChain.state ((clock z.1.1).count z.2) i z.1.2

theorem measurable_phase (i : E) (clock : Ω → Epochs)
    (hm : ∀ n, Measurable (fun w => (clock w).time n)) : Measurable (phase i clock) := by
  have h : Measurable (fun z : ℕ × RandomMapChain.Maps E => RandomMapChain.state z.1 i z.2) :=
    measurable_from_prod_countable_right (fun n => RandomMapChain.measurable_state n i)
  exact h.comp ((Epochs.measurable_count (fun n => (hm n).comp (measurable_fst.comp measurable_fst)) measurable_snd).prodMk
    (measurable_snd.comp measurable_fst))

namespace Canonical
open Exponential
/-- The positive-rate proposal clock on the exponential product space. -/
noncomputable def clock (c : ℝ≥0) (hc : 0 < c) : Gaps → Epochs :=
  Classical.choose (PoissonArrival.canonical_process c hc)

theorem clock_measurable (c : ℝ≥0) (hc : 0 < c) (j : ℕ) :
    Measurable (fun w => (clock c hc w).time j) := (Classical.choose_spec (PoissonArrival.canonical_process c hc)).1 j

theorem clock_process (c : ℝ≥0) (hc : 0 < c) :
    IsPoissonProcess (fun t w => (clock c hc w).count t) c (gapLaw c) :=
  (Classical.choose_spec (PoissonArrival.canonical_process c hc)).2.2

variable [DecidableEq E] (q : E → E → ℝ≥0)
noncomputable abbrev switchClock := clock (FiniteJumpRates.speed q) (FiniteJumpRates.speed_pos q)
noncomputable abbrev environmentLaw := (gapLaw (FiniteJumpRates.speed q)).prod (RandomMapChain.law (FiniteJumpRates.kernel q))
noncomputable abbrev modulator (i : E) := phase i (switchClock q)

/-- The sample used by the time change has the finite-grid law of the Markov
chain with the prescribed switching rates, in the same construction. -/
theorem environment_grid (i : E) (t : ℕ → ℝ≥0) (ht : Monotone t) (h0 : t 0 = 0) (A : List (Set E)) :
    environmentLaw q {z | ∀ j (h : j < A.length), modulator q i (z,t (j+1)) ∈ A[j]} =
      Uniformization.cylinderProbability (FiniteJumpRates.kernel q)
        (fun j => Poisson.countLaw (FiniteJumpRates.speed q) (t (j+1)-t j)) i A := by
  let := isProbabilityMeasure_expMeasure (show 0 < (FiniteJumpRates.speed q : ℝ) from FiniteJumpRates.speed_pos q)
  let : IsProbabilityMeasure (gapLaw (FiniteJumpRates.speed q)) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  exact Uniformization.path_grid (FiniteJumpRates.kernel q) (clock_process _ _) t ht h0 i A

/-- Every finite switching rate array and nonnegative intensity vector admit
a realization, including two-state switches and silent states. -/
theorem arrival_grid (i : E) {n : ℕ} (t : Fin (n+1) → ℝ≥0) (ht : Monotone t) (k : Fin n → ℕ)
    {B : Set (Gaps × RandomMapChain.Maps E)} (hB : MeasurableSet B) :
    ((environmentLaw q).prod (gapLaw 1)) {z | z.1 ∈ B ∧
      gridCounts (counts rate (modulator q i) (clock 1 one_pos)) t z = k} =
      ∫⁻ w in B, ∏ j : Fin n, poissonMeasure (exposure rate (fun u => modulator q i (w,u))
        (t j.castSucc) (t j.succ)) {k j} ∂environmentLaw q := by
  let := isProbabilityMeasure_expMeasure (show 0 < (FiniteJumpRates.speed q : ℝ) from FiniteJumpRates.speed_pos q)
  let := isProbabilityMeasure_expMeasure (show (0 : ℝ)<1 from one_pos)
  let : IsProbabilityMeasure (gapLaw (FiniteJumpRates.speed q)) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let : IsProbabilityMeasure (gapLaw 1) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let : IsProbabilityMeasure (gapLaw ((1 : ℝ≥0) : ℝ)) := by simpa using (inferInstance : IsProbabilityMeasure (gapLaw 1))
  exact joint_grid rate _ _ _ (measurable_phase _ _ (clock_measurable _ _)) _ (clock_measurable _ _) (clock_process _ _) t ht k hB

end Canonical
end LeanQueueingTheory.ContinuousTime.ModulatedPoisson
