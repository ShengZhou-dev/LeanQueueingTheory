import LeanQueueingTheory.Probability.ExponentialRestart
import LeanQueueingTheory.Probability.PoissonArrivalCount
import LeanQueueingTheory.ContinuousTime.RenewalReward
import LeanQueueingTheory.ContinuousTime.PoissonProcess

/-! # Regeneration of Poisson arrivals at deterministic observation times -/
namespace LeanQueueingTheory.ContinuousTime.PoissonArrival
open MeasureTheory ProbabilityTheory Set Filter
open LeanQueueingTheory.Probability.Exponential LeanQueueingTheory.Probability.IidSequence
open scoped ENNReal NNReal

def prefixTime (n : ℕ) (w : Gaps) : ℝ := ∑ i ∈ Finset.range n, w i

@[fun_prop] theorem measurable_prefixTime (n : ℕ) : Measurable (prefixTime n) :=
  Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)

/-- Restart with the residual of the straddling gap followed by the original
later gaps. Simultaneous equality with an epoch puts the observation in the
next gap. -/
noncomputable def restart (e : Gaps → Epochs) (t : ℝ) (w : Gaps) : Gaps :=
  let n := (e w).count t
  excess (t - prefixTime n w) (suffix n w)

variable {r : ℝ} (hr : 0 < r) (e : Gaps → Epochs)
  (hm : ∀ n, Measurable (fun w => (e w).time n))
  (he : ∀ᵐ w ∂gapLaw r, ∀ n, (e w).time n = prefixTime (n+1) w)

include hm in
@[fun_prop] theorem measurable_restart (t : ℝ) : Measurable (restart e t) := by
  have h : Measurable (fun p : ℕ × Gaps => excess (t - prefixTime p.1 p.2) (suffix p.1 p.2)) := by
    apply measurable_from_prod_countable_right
    intro n
    exact measurable_excess.comp ((measurable_const.sub (measurable_prefixTime n)).prodMk (measurable_suffix n))
  exact h.comp ((Epochs.measurable_count hm measurable_const).prodMk measurable_id)

include hr in
theorem prefix_law (n : ℕ) :
    HasLaw (fun w => (prefixTime n w, suffix n w)) (((gapLaw r).map (prefixTime n)).prod (gapLaw r)) (gapLaw r) := by
  let := isProbabilityMeasure_expMeasure hr
  let : IsProbabilityMeasure (gapLaw r) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have h := (prefix_indep_suffix (expMeasure r) n).comp (Finset.measurable_fun_sum Finset.univ
    (fun i _ => measurable_pi_apply i) : Measurable (fun v : Fin n → ℝ => ∑ i, v i)) measurable_id
  have hi : IndepFun (prefixTime n) (suffix n) (gapLaw r) := by
    unfold prefixTime
    convert h using 1
    funext w
    exact (Fin.sum_univ_eq_sum_range w n).symm
    all_goals rfl
  exact hi.hasLaw_prod ⟨(measurable_prefixTime n).aemeasurable,rfl⟩ (suffix_law (expMeasure r) n)

include hr he in
private theorem restart_at_count {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {B : Set Gaps} (hB : MeasurableSet B) :
    gapLaw r {w | (e w).count t = n ∧ restart e t w ∈ B} =
      gapLaw r {w | (e w).count t = n} * gapLaw r B := by
  let := isProbabilityMeasure_expMeasure hr
  let : IsProbabilityMeasure (gapLaw r) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let C : Set (ℝ × Gaps) := {p | p.1 ≤ t ∧ t-p.1 < p.2 0}
  let D := C ∩ (fun p : ℝ × Gaps => excess (t-p.1) p.2) ⁻¹' B
  have hC : MeasurableSet C := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt (measurable_const.sub measurable_fst) ((measurable_pi_apply 0).comp measurable_snd))
  have hD : MeasurableSet D := hC.inter
    ((measurable_excess.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)) hB)
  let X := fun w => (prefixTime n w, suffix n w)
  have hcount : {w | (e w).count t = n} =ᵐ[gapLaw r] X ⁻¹' C := by
    filter_upwards [he] with w hw
    have bound (j : ℕ) : (e w).boundary j = prefixTime j w := by cases j <;> simp_all [Epochs.boundary, prefixTime]
    have hn : (e w).count t = n ↔ t ∈ Ico ((e w).boundary n) ((e w).boundary (n+1)) :=
      ⟨fun h => h ▸ (e w).count_bounds ht, (e w).count_on_cycle⟩
    change ((e w).count t = n) = (prefixTime n w ≤ t ∧ t-prefixTime n w < suffix n w 0)
    rw [propext hn, Set.mem_Ico, bound, bound]
    simp only [prefixTime, Finset.sum_range_succ, suffix, Nat.add_zero]
    grind
  have hboth : {w | (e w).count t = n ∧ restart e t w ∈ B} =ᵐ[gapLaw r] X ⁻¹' D := by
    filter_upwards [hcount] with w hw
    apply propext
    change ((e w).count t = n ∧ _) ↔ (X w ∈ C ∧ _)
    change ((e w).count t = n) = (X w ∈ C) at hw
    constructor
    · rintro ⟨hn,hb⟩
      exact ⟨hw ▸ hn, by simpa only [restart,hn,X,Set.mem_preimage] using hb⟩
    · rintro ⟨hc,hb⟩
      have hn : (e w).count t = n := hw.mpr hc
      exact ⟨hn, by simpa only [restart,hn,X,Set.mem_preimage] using hb⟩
  have hslice (x : ℝ) : gapLaw r (Prod.mk x ⁻¹' D) = gapLaw r (Prod.mk x ⁻¹' C) * gapLaw r B := by
    by_cases hx : x ≤ t
    · have c : Prod.mk x ⁻¹' C = {w : Gaps | t-x < w 0} := by ext w; simp [C, hx]
      have d : Prod.mk x ⁻¹' D = {w : Gaps | t-x < w 0 ∧ excess (t-x) w ∈ B} := by ext w; simp [D, C, hx]
      have law : HasLaw (fun w : Gaps => w 0) (expMeasure r) (gapLaw r) :=
        ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ _⟩
      rw [c,d,excess_slice hr (sub_nonneg.mpr hx) hB]
      rw [law.measure_eq (p := fun z => t-x < z) measurableSet_Ioi]
      rfl
    · have c : Prod.mk x ⁻¹' C = ∅ := by ext w; simp [C, hx]
      have d : Prod.mk x ⁻¹' D = ∅ := by ext w; simp [D,C,hx]
      simp [c,d]
  let Q := ((gapLaw r).map (prefixTime n)).prod (gapLaw r)
  have law : HasLaw X Q (gapLaw r) := prefix_law hr n
  have meas (A) (ha : MeasurableSet A) : gapLaw r (X ⁻¹' A) = Q A := law.measure_eq (p := fun z => z ∈ A) ha
  rw [measure_congr hboth, measure_congr hcount, meas D hD, meas C hC]
  change Q D = Q C * gapLaw r B
  rw [show Q D = _ from Measure.prod_apply hD, show Q C = _ from Measure.prod_apply hC]
  simp_rw [hslice]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hC)]

include hr hm he in
/-- At a fixed horizon the entire sequence of subsequent waiting times is iid
exponential and independent of the number of arrivals up to the horizon. -/
theorem restart_law_indep {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (restart e t) (gapLaw r) (gapLaw r) ∧
      IndepFun (fun w => (e w).count t) (restart e t) (gapLaw r) := by
  let P := gapLaw r
  let := isProbabilityMeasure_expMeasure hr
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let N := fun w => (e w).count t
  have hN : Measurable N := Epochs.measurable_count hm measurable_const
  have hR := measurable_restart e hm t
  have factor (A : Set ℕ) (B : Set Gaps) (hB : MeasurableSet B) :
      P (N ⁻¹' A ∩ restart e t ⁻¹' B) = P (N ⁻¹' A) * P B := by
    have hslice : (P.restrict (restart e t ⁻¹' B)).map N = P B • P.map N := by
      apply Measure.ext_of_singleton
      intro n
      rw [Measure.map_apply hN (measurableSet_singleton n), Measure.restrict_apply (hN (measurableSet_singleton n)),
        Measure.smul_apply, smul_eq_mul, Measure.map_apply hN (measurableSet_singleton n), mul_comm]
      exact restart_at_count hr e he ht n hB
    have ha : MeasurableSet A := .of_discrete
    have hab := congrArg (fun m : Measure ℕ => m A) hslice
    change (P.restrict (restart e t ⁻¹' B)).map N A = (P B • P.map N) A at hab
    rw [Measure.map_apply hN ha, Measure.restrict_apply (hN ha), Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hN ha, mul_comm] at hab
    exact hab
  have marg (B : Set Gaps) (hB : MeasurableSet B) : P (restart e t ⁻¹' B) = P B := by
    simpa only [preimage_univ, univ_inter, measure_univ, one_mul] using factor univ B hB
  constructor
  · refine ⟨hR.aemeasurable, ?_⟩
    ext B hB
    rw [Measure.map_apply hR hB]
    exact marg B hB
  · apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B _ hB
    rw [factor A B hB, marg B hB]

private theorem restart_prefix (t : ℝ) (w : Gaps) (k : ℕ) :
    prefixTime (k+1) (restart e t w) = prefixTime ((e w).count t+k+1) w - t := by
  let n := (e w).count t
  change prefixTime (k+1) (excess (t-prefixTime n w) (suffix n w)) = prefixTime (n+k+1) w - t
  induction k with
  | zero =>
    simp [prefixTime, excess, prepend, suffix, Finset.sum_range_succ]
    ring
  | succ k ih =>
    rw [show n+(k+1)+1 = (n+k+1)+1 by omega]
    change (∑ i ∈ Finset.range (k+1+1), _) = (∑ i ∈ Finset.range (n+k+1+1), _) - t
    rw [Finset.sum_range_succ _ (k+1), Finset.sum_range_succ _ (n+k+1)]
    change prefixTime (k+1) _ + w (n+(1+k)) = _
    rw [ih, show n+(1+k) = n+k+1 by omega]
    unfold prefixTime
    ring

include hr hm he in
theorem restart_counts {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ w ∂gapLaw r, ∀ u : ℝ, (e w).count (t+u) - (e w).count t = (e (restart e t w)).count u := by
  have hl := (restart_law_indep hr e hm he ht).1
  have transf := Measure.tendsto_ae_map hl.aemeasurable
  rw [hl.map_eq] at transf
  have hnew := transf.eventually he
  filter_upwards [he, hnew] with w hw hnew u
  let n := (e w).count t
  have hle (k : ℕ) : (e w).count (t+u) - n ≤ k ↔ (e (restart e t w)).count u ≤ k := by
    rw [Nat.sub_le_iff_le_add, Nat.add_comm k n, Epochs.count_le, Epochs.count_le,
      hw, hnew, restart_prefix]
    change t+u < prefixTime (n+k+1) w ↔ u < prefixTime (n+k+1) w - t
    constructor <;> intro h <;> linarith
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

end LeanQueueingTheory.ContinuousTime.PoissonArrival
