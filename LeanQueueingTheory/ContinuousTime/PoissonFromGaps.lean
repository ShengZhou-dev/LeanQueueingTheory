import LeanQueueingTheory.ContinuousTime.PoissonRestart

/-! # Poisson counting process constructed from independent exponential gaps -/
namespace LeanQueueingTheory.ContinuousTime.PoissonArrival
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability
open Exponential
open scoped ENNReal NNReal

noncomputable def inc (e : Gaps → Epochs) (a b : ℝ≥0) (w : Gaps) :=
  (e w).count b - (e w).count a

private def gridEvent (e : Gaps → Epochs) {n : ℕ} (t : Fin (n+1) → ℝ≥0) (k : Fin n → ℕ) :=
  {w | ∀ i, inc e (t i.castSucc) (t i.succ) w = k i}

variable {r : ℝ≥0} (hr : 0 < r) (e : Gaps → Epochs)
  (hm : ∀ n, Measurable (fun w => (e w).time n))
  (he : ∀ᵐ w ∂gapLaw r, ∀ n, (e w).time n = prefixTime (n+1) w)
  (hfirst : ∀ w, 0 < (e w).time 0)
  (hl : ∀ t : ℝ≥0, HasLaw (fun w => (e w).count t) (Poisson.countLaw r t) (gapLaw r))

include hm in
private theorem measurable_inc (a b : ℝ≥0) : Measurable (inc e a b) :=
  (Epochs.measurable_count hm measurable_const).sub (Epochs.measurable_count hm measurable_const)

include hm in
private theorem measurable_grid {n : ℕ} (t : Fin (n+1) → ℝ≥0) (k : Fin n → ℕ) :
    MeasurableSet (gridEvent e t k) := by
  change MeasurableSet {w | ∀ i : Fin n, inc e (t i.castSucc) (t i.succ) w = k i}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (measurable_inc e hm _ _) measurable_const)

include hr hm he in
private theorem shift_inc (s : ℝ≥0) : ∀ᵐ w ∂gapLaw r, ∀ a b : ℝ≥0, s ≤ a → a ≤ b →
    inc e a b w = inc e (a-s) (b-s) (restart e s w) := by
  filter_upwards [restart_counts hr e hm he s.coe_nonneg] with w hw a b hsa hab
  have h (x : ℝ≥0) (hx : s ≤ x) : (e w).count x - (e w).count s = (e (restart e s w)).count (x-s : ℝ≥0) := by
    simpa only [NNReal.coe_sub hx, add_sub_cancel] using hw ((x-s : ℝ≥0) : ℝ)
  rw [inc,inc, ← h a hsa, ← h b (hsa.trans hab)]
  have hac : (e w).count s ≤ (e w).count a := (e w).count_mono hsa
  omega

include hfirst in
private theorem count_zero (w : Gaps) : (e w).count 0 = 0 :=
  Nat.eq_zero_of_le_zero (((e w).count_le 0 0).mpr (hfirst w))

include hr hm he hfirst hl in
private theorem anchored_grid {n : ℕ} (t : Fin (n+1) → ℝ≥0) (ht : Monotone t) (h0 : t 0 = 0)
    (k : Fin n → ℕ) :
    gapLaw r (gridEvent e t k) = ∏ i, Poisson.countLaw r (t i.succ - t i.castSucc) {k i} := by
  let := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  let : IsProbabilityMeasure (gapLaw r) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  induction n with
  | zero => simp [gridEvent]
  | succ n ih =>
    let s := t 1
    let u : Fin (n+1) → ℝ≥0 := fun i => t i.succ - s
    let k' := fun i : Fin n => k i.succ
    let A : Set ℕ := {k 0}
    let B := gridEvent e u k'
    let N := fun w => (e w).count s
    have hB := measurable_grid e hm u k'
    have split : gridEvent e t k =ᵐ[gapLaw r] (N ⁻¹' A ∩ restart e s ⁻¹' B : Set Gaps) := by
      filter_upwards [shift_inc hr e hm he s] with w hw
      have head : inc e (t (0 : Fin (n+1)).castSucc) (t (0 : Fin (n+1)).succ) w = N w := by
        change (e w).count s - (e w).count (t 0) = _
        rw [h0, NNReal.coe_zero, count_zero e hfirst, Nat.sub_zero]
      have tail (i : Fin n) : inc e (t i.succ.castSucc) (t i.succ.succ) w =
          inc e (u i.castSucc) (u i.succ) (restart e s w) := by
        exact hw _ _ (ht (by change (1 : ℕ) ≤ i.val+1; omega)) (ht (Fin.castSucc_le_succ _))
      change (∀ i : Fin (n+1), inc e (t i.castSucc) (t i.succ) w = k i) =
        (N w = k 0 ∧ ∀ i : Fin n, inc e (u i.castSucc) (u i.succ) (restart e s w) = k i.succ)
      apply propext
      constructor
      · intro h
        exact ⟨head ▸ h 0, fun i => tail i ▸ h i.succ⟩
      · rintro ⟨h0,hs⟩ i
        cases i using Fin.cases with
        | zero => exact head.trans h0
        | succ i => exact (tail i).trans (hs i)
    have regen := restart_law_indep hr e hm he s.coe_nonneg
    have hA : gapLaw r (N ⁻¹' A) = Poisson.countLaw r s {k 0} := (hl s).measure_eq (p := fun z => z = k 0) (measurableSet_singleton _)
    have hR : gapLaw r (restart e s ⁻¹' B) = gapLaw r B := regen.1.measure_eq (p := fun w => w ∈ B) hB
    have hu : Monotone u := fun _ _ hij => tsub_le_tsub_right (ht (Fin.succ_le_succ_iff.mpr hij)) _
    have hu0 : u 0 = 0 := tsub_self _
    have ind : IndepFun N (restart e s) (gapLaw r) := regen.2
    rw [measure_congr split, ind.measure_inter_preimage_eq_mul A B (measurableSet_singleton _) hB, hA, hR,
      Fin.prod_univ_succ]
    change _ * gapLaw r (gridEvent e u k') = _
    rw [ih u hu hu0 k']
    congr 1
    · change _ = Poisson.countLaw r (s - t 0) _
      rw [h0, tsub_zero]
    · apply Finset.prod_congr rfl
      intro i _
      have hs : s ≤ t i.castSucc.succ := ht (by change (1 : ℕ) ≤ i.val+1; omega)
      change Poisson.countLaw r ((t i.succ.succ - s) - (t i.castSucc.succ - s)) _ = _
      rw [tsub_tsub_tsub_cancel_right hs]
      rfl

include hr hm he hfirst hl in
theorem grid_law {n : ℕ} (t : Fin (n+1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun w (i : Fin n) => inc e (t i.castSucc) (t i.succ) w)
      (Measure.pi (fun i : Fin n => Poisson.countLaw r (t i.succ-t i.castSucc))) (gapLaw r) := by
  let s := t 0
  let u i := t i - s
  have hu : Monotone u := fun _ _ hij => tsub_le_tsub_right (ht hij) _
  have hu0 : u 0 = 0 := tsub_self _
  have hmeas := measurable_pi_iff.mpr (fun i : Fin n => measurable_inc e hm (t i.castSucc) (t i.succ))
  refine ⟨hmeas.aemeasurable, Measure.ext_of_singleton (fun k => ?_)⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton _), Measure.pi_singleton]
  have agree : (fun w (i : Fin n) => inc e (t i.castSucc) (t i.succ) w) ⁻¹' {k} =ᵐ[gapLaw r]
      restart e s ⁻¹' gridEvent e u k := by
    filter_upwards [shift_inc hr e hm he s] with w hw
    change ((fun i : Fin n => inc e (t i.castSucc) (t i.succ) w) = k) = (∀ i, _)
    rw [funext_iff]
    apply propext
    apply forall_congr'
    intro i
    rw [hw _ _ (ht (Fin.zero_le _)) (ht (Fin.castSucc_le_succ _))]
  have hR : gapLaw r (restart e s ⁻¹' gridEvent e u k) = gapLaw r (gridEvent e u k) :=
    (restart_law_indep hr e hm he s.coe_nonneg).1.measure_eq (p := fun w => w ∈ gridEvent e u k) (measurable_grid e hm u k)
  rw [measure_congr agree,hR,anchored_grid hr e hm he hfirst hl u hu hu0 k]
  apply Finset.prod_congr rfl
  intro i _
  rw [show u i.succ - u i.castSucc = t i.succ - t i.castSucc from tsub_tsub_tsub_cancel_right (ht (Fin.zero_le _))]

include hr hm he hl in
theorem increment_law {a b : ℝ≥0} (hab : a ≤ b) :
    HasLaw (inc e a b) (Poisson.countLaw r (b-a)) (gapLaw r) := by
  have hR := (restart_law_indep hr e hm he a.coe_nonneg).1
  apply ((hl (b-a)).comp hR).congr
  filter_upwards [restart_counts hr e hm he a.coe_nonneg] with w hw
  simpa only [NNReal.coe_sub hab, add_sub_cancel, inc, Function.comp_apply] using hw ((b-a : ℝ≥0) : ℝ)

include hr hm he hfirst hl in
/-- The actual epoch counter built from exponential gaps has independent
Poisson increments on every finite nondecreasing grid, including repeated times. -/
theorem isPoissonProcess : IsPoissonProcess (fun t w => (e w).count t) r (gapLaw r) := by
  let := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  let : IsProbabilityMeasure (gapLaw r) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  refine ⟨fun _ => Epochs.measurable_count hm measurable_const, count_zero e hfirst,
    fun w _ _ hab => (e w).count_mono hab, ?_, fun _ _ hab => increment_law hr e hm he hl hab, ?_⟩
  · intro w t
    exact ((e w).count_right_continuous (t : ℝ)).comp NNReal.continuous_coe.continuousWithinAt (fun _ h => h)
  · intro n t ht
    apply (iIndepFun_iff_hasLaw_pi_pi (fun i : Fin n => increment_law hr e hm he hl (ht (Fin.castSucc_le_succ i)))).mpr
    exact grid_law hr e hm he hfirst hl t ht

/-- Realization on a countable product of exponential laws. The same epochs
witness both the iid-gap description and the point-process description. -/
theorem canonical_process (r : ℝ≥0) (hr : 0 < r) :
    ∃ e : Gaps → Epochs, (∀ n, Measurable (fun w => (e w).time n)) ∧
      (∀ᵐ w ∂gapLaw r, ∀ n, (e w).time n = prefixTime (n+1) w) ∧
      IsPoissonProcess (fun t w => (e w).count t) r (gapLaw r) := by
  obtain ⟨e,hm,hfirst,he,hl⟩ := Poisson.canonical_count_stream r hr
  exact ⟨e,hm,he,isPoissonProcess hr e hm he hfirst hl⟩

end LeanQueueingTheory.ContinuousTime.PoissonArrival
