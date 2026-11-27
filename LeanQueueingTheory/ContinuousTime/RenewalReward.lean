import LeanQueueingTheory.ContinuousTime.RenewalRecurrence
import Mathlib.Probability.StrongLaw

/-! # Renewal rewards for continuous observation windows -/
namespace LeanQueueingTheory.ContinuousTime.Epochs
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- Ordinary renewal epochs including the initialization at zero. -/
def boundary (e : Epochs) : ℕ → ℝ
  | 0 => 0
  | n+1 => e.time n

theorem boundary_strict (e : Epochs) (h : 0 < e.time 0) : StrictMono e.boundary := by
  apply strictMono_nat_of_lt_succ
  rintro (_ | n)
  · exact h
  · exact e.ordered (Nat.lt_succ_self n)

theorem count_bounds (e : Epochs) {t : ℝ} (ht : 0 ≤ t) :
    e.boundary (e.count t) ≤ t ∧ t < e.boundary (e.count t + 1) := by
  refine ⟨?_, (e.count_le t _).mp le_rfl⟩
  cases hn : e.count t with
  | zero => exact ht
  | succ n =>
    change e.time n ≤ t
    by_contra! h
    have hn' := (e.count_le t n).mpr h
    omega

theorem count_atTop (e : Epochs) : Tendsto e.count atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (e.time n)] with t ht
  have : ¬ e.count t ≤ n := fun hn => ht.not_gt ((e.count_le t n).mp hn)
  omega

private theorem shifted_average {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => f (n+1) / n) atTop (𝓝 a) := by
  have hr : Tendsto (fun n : ℕ => 1 + (1 : ℝ)/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hl := (h.comp (tendsto_add_atTop_nat 1)).mul hr
  rw [mul_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  dsimp
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Transfer the two empirical cycle averages to every real observation horizon,
including the contribution of the unfinished last cycle. -/
theorem reward_limit (e : Epochs) (h₀ : 0 < e.time 0) {A : ℝ → ℝ} (hA : Monotone A)
    (hnn : ∀ t, 0 ≤ A t) {m a : ℝ} (hm : 0 < m)
    (hTime : Tendsto (fun n : ℕ => e.boundary n/n) atTop (𝓝 m))
    (hReward : Tendsto (fun n : ℕ => A (e.boundary n)/n) atTop (𝓝 a)) :
    Tendsto (fun t => A t / t) atTop (𝓝 (a/m)) := by
  have hlo := (hReward.div (shifted_average hTime) hm.ne').comp e.count_atTop
  have hhi := ((shifted_average hReward).div hTime hm.ne').comp e.count_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  all_goals
    filter_upwards [eventually_gt_atTop (0 : ℝ), e.count_atTop.eventually (eventually_gt_atTop 0)] with t ht hn
    have hc := e.count_bounds ht.le
    have hp : 0 < e.boundary (e.count t) := (e.boundary_strict h₀) hn
    dsimp
    rw [div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (e.count t : ℝ) ≠ 0)]
  · exact div_le_div₀ (hnn _) (hA hc.1) ht hc.2.le
  · exact div_le_div₀ (hnn _) (hA hc.2.le) hp hc.1

theorem count_on_cycle (e : Epochs) {n : ℕ} {u : ℝ}
    (hu : u ∈ Ico (e.boundary n) (e.boundary (n+1))) : e.count u = n := by
  apply le_antisymm ((e.count_le _ _).mpr hu.2)
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    apply Nat.lt_of_not_ge
    exact fun hc => (not_lt_of_ge hu.1) ((e.count_le u n).mp hc)

theorem age_eq (e : Epochs) (u : ℝ) : e.age u = u - e.boundary (e.count u) := by
  unfold age
  cases e.count u <;> simp [boundary]

theorem measurable_age (e : Epochs) : Measurable e.age := by
  simp_rw [funext e.age_eq]
  exact measurable_id.sub ((measurable_of_countable e.boundary).comp e.count_mono.measurable)

theorem measurable_residualLifetime (e : Epochs) : Measurable e.residualLifetime :=
  ((measurable_of_countable e.time).comp e.count_mono.measurable).sub measurable_id

/-- Total observation time spent in an event between the origin and the horizon. -/
noncomputable def occupationTime (event : Set ℝ) (T : ℝ) := volume.real (Ico 0 T ∩ event)

private theorem finite_window (event : Set ℝ) (a b : ℝ) : volume (Ico a b ∩ event) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp : volume (Ico a b) ≠ ⊤) (measure_mono inter_subset_left)

theorem occupation_mono (event : Set ℝ) : Monotone (occupationTime event) :=
  fun _ t h => measureReal_mono (inter_subset_inter_left _ (Ico_subset_Ico_right h)) (finite_window event 0 t)

private theorem cycle_occupation (e : Epochs) (h₀ : 0 < e.time 0) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    let a := e.boundary n
    let b := e.boundary (n+1)
    volume.real (Ico a b ∩ e.age ⁻¹' Iic x) = min x (b-a) ∧
    volume.real (Ico a b ∩ e.residualLifetime ⁻¹' Iic x) = min x (b-a) := by
  intro a b
  have hab : a ≤ b := (e.boundary_strict h₀).monotone (Nat.le_succ n)
  have age (u : ℝ) (hu : u ∈ Ico a b) : e.age u = u-a := by
    rw [e.age_eq, e.count_on_cycle hu]
  have rem (u : ℝ) (hu : u ∈ Ico a b) : e.residualLifetime u = b-u := by
    rw [residualLifetime, e.count_on_cycle hu]
    rfl
  constructor
  · by_cases h : b ≤ a+x
    · have he : Ico a b ∩ e.age ⁻¹' Iic x = Ico a b := by
        apply inter_eq_left.mpr
        intro u hu
        change e.age u ≤ x
        rw [age u hu]
        linarith [hu.2]
      rw [he, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hab), min_eq_right (by linarith)]
    · have he : Ico a b ∩ e.age ⁻¹' Iic x = Icc a (a+x) := by
        ext u
        constructor
        · rintro ⟨hu,hr⟩
          change e.age u ≤ x at hr
          rw [age u hu] at hr
          exact ⟨hu.1, by linarith⟩
        · rintro ⟨hu,hv⟩
          have hu' : u ∈ Ico a b := ⟨hu, by linarith⟩
          refine ⟨hu', ?_⟩
          change e.age u ≤ x
          rw [age u hu']
          linarith
      rw [he, Real.volume_real_Icc, min_eq_left (by linarith), max_eq_left (by linarith)]
      ring
  · have he : Ico a b ∩ e.residualLifetime ⁻¹' Iic x = Ico (max a (b-x)) b := by
      ext u
      constructor
      · rintro ⟨hu,hr⟩
        change e.residualLifetime u ≤ x at hr
        rw [rem u hu] at hr
        exact ⟨max_le hu.1 (by linarith), hu.2⟩
      · rintro ⟨hu,hv⟩
        have hu' : u ∈ Ico a b := ⟨(le_max_left _ _).trans hu, hv⟩
        refine ⟨hu', ?_⟩
        change e.residualLifetime u ≤ x
        rw [rem u hu']
        linarith [(le_max_right a (b-x)).trans hu]
    rw [he, Real.volume_real_Ico, max_eq_left (by grind)]
    by_cases h : a ≤ b-x
    · rw [max_eq_right h, min_eq_left (by linarith)]
      ring
    · rw [max_eq_left (le_of_not_ge h), min_eq_right (by linarith)]

/-- Finite-cycle occupation identity for either recurrence time. -/
theorem recurrence_occupation_at_epochs (e : Epochs) (h₀ : 0 < e.time 0) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    let total := ∑ i ∈ Finset.range n, min x (e.boundary (i+1) - e.boundary i)
    occupationTime (e.age ⁻¹' Iic x) (e.boundary n) = total ∧
      occupationTime (e.residualLifetime ⁻¹' Iic x) (e.boundary n) = total := by
  have accum (event : Set ℝ) (hm : MeasurableSet event) (j : ℕ) :
      occupationTime event (e.boundary (j+1)) = occupationTime event (e.boundary j) +
        volume.real (Ico (e.boundary j) (e.boundary (j+1)) ∩ event) := by
    have h0 : 0 ≤ e.boundary j := (e.boundary_strict h₀).monotone (Nat.zero_le j)
    have hj := (e.boundary_strict h₀).monotone (Nat.le_succ j)
    rw [occupationTime, ← Ico_union_Ico_eq_Ico h0 hj, union_inter_distrib_right]
    exact measureReal_union (disjoint_left.mpr (fun _ h h' => h.1.2.not_ge h'.1.1))
      (measurableSet_Ico.inter hm) (finite_window _ _ _) (finite_window _ _ _)
  induction n with
  | zero => simp [occupationTime, boundary]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [accum _ (e.measurable_age measurableSet_Iic), accum _ (e.measurable_residualLifetime measurableSet_Iic),
      ih.1, ih.2, (e.cycle_occupation h₀ hx n).1, (e.cycle_occupation h₀ hx n).2, Finset.sum_range_succ]
    exact ⟨rfl,rfl⟩

end LeanQueueingTheory.ContinuousTime.Epochs

namespace LeanQueueingTheory.ContinuousTime.EquilibriumInterval
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- Expected time below a recurrence threshold in a complete gap equals the
integrated tail in (2.2.67). Endpoint atoms in the gap law are allowed. -/
theorem expected_clipped_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ᵐ z ∂μ, 0 ≤ z)
    (hi : Integrable (fun z : ℝ => z) μ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ z, min x z ∂μ = (∫⁻ u in Icc 0 x, μ (Ioi u)).toReal := by
  have hmreg : MeasurableSet region :=
    (measurableSet_le measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  rw [← age_occupation, occupation, Measure.restrict_apply (measurable_fst measurableSet_Iic),
    Measure.prod_apply_symm ((measurable_fst measurableSet_Iic).inter hmreg)]
  have hmin : Integrable (fun z => min x z) μ := (integrable_const x (μ := μ)).inf hi
  have hnn : ∀ᵐ z ∂μ, 0 ≤ min x z := hn.mono (fun _ hz => le_min hx hz)
  rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ofReal_integral_eq_lintegral_ofReal hmin hnn]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hn] with z hz
  by_cases hzx : z ≤ x
  · have he : (fun u : ℝ => (u,z)) ⁻¹' (Prod.fst ⁻¹' Iic x ∩ region) = Ico 0 z := by
      ext u
      change (u ≤ x ∧ 0 ≤ u ∧ u < z) ↔ (0 ≤ u ∧ u < z)
      grind
    rw [he, Real.volume_Ico, sub_zero, min_eq_right hzx]
  · have he : (fun u : ℝ => (u,z)) ⁻¹' (Prod.fst ⁻¹' Iic x ∩ region) = Icc 0 x := by
      ext u
      change (u ≤ x ∧ 0 ≤ u ∧ u < z) ↔ (0 ≤ u ∧ u ≤ x)
      grind
    rw [he, Real.volume_Icc, sub_zero, min_eq_left (le_of_not_ge hzx)]

/-- Uniformly sampling the observation time on a growing real window of a
single ordinary iid renewal path gives the equilibrium recurrence CDF almost
surely at each nonnegative threshold. No nonarithmetic hypothesis is needed. -/
theorem empirical_recurrence_cdfs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (e : Ω → Epochs) (X : ℕ → Ω → ℝ) (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (epochs : ∀ j, (fun ω => (e ω).time j) =ᵐ[P] fun ω => ∑ i ∈ Finset.range (j+1), X i ω)
    (hpos : ∀ᵐ z ∂μ, 0 < z) (hi : Integrable (fun z : ℝ => z) μ) (hm : 0 < ∫ z, z ∂μ)
    {x : ℝ} (hx : 0 ≤ x) :
    let H := (∫⁻ u in Icc 0 x, μ (Ioi u)).toReal / (∫ z, z ∂μ)
    ∀ᵐ ω ∂P, Tendsto (fun t => Epochs.occupationTime ((e ω).age ⁻¹' Iic x) t/t) atTop (𝓝 H) ∧
      Tendsto (fun t => Epochs.occupationTime ((e ω).residualLifetime ⁻¹' Iic x) t/t) atTop (𝓝 H) := by
  let g := fun z : ℝ => min x z
  have hg : Measurable g := measurable_const.min measurable_id
  have hX0 := (hlaw 0).identDistrib (HasLaw.id (μ := μ))
  have htime := strong_law_ae_real X (hX0.integrable_iff.mpr hi) (fun _ _ hij => hind.indepFun hij)
    (fun i => (hlaw i).identDistrib (hlaw 0))
  have hind' := hind.comp (fun _ => g) (fun _ => hg)
  have hr := strong_law_ae_real (fun i => g ∘ X i)
    ((hX0.comp hg).integrable_iff.mpr ((integrable_const x).inf hi))
    (fun _ _ hij => hind'.indepFun hij) (fun i => ((hlaw i).identDistrib (hlaw 0)).comp hg)
  rw [(hlaw 0).integral_eq] at htime
  have heq : ∫ ω, (g ∘ X 0) ω ∂P = (∫⁻ u in Icc 0 x, μ (Ioi u)).toReal := by
    rw [(hlaw 0).integral_comp hg.aestronglyMeasurable]
    exact expected_clipped_gap μ (hpos.mono (fun _ hz => hz.le)) hi hx
  rw [heq] at hr
  have hp := ((hlaw 0).ae_iff (p := fun z => 0 < z) (by fun_prop)).mpr hpos
  filter_upwards [htime, hr, ae_all_iff.mpr epochs, hp] with ω ht hr hsum hp
  have hb (n : ℕ) : (e ω).boundary n = ∑ i ∈ Finset.range n, X i ω := by
    cases n with
    | zero => simp [Epochs.boundary]
    | succ n => exact hsum n
  have gap (n : ℕ) : (e ω).boundary (n+1) - (e ω).boundary n = X n ω := by
    rw [hb, hb, Finset.sum_range_succ, add_sub_cancel_left]
  have h₀ : 0 < (e ω).time 0 := by simpa [hsum 0] using hp
  have ht' : Tendsto (fun n : ℕ => (e ω).boundary n/n) atTop (𝓝 (∫ z, z ∂μ)) := by
    simpa only [hb] using ht
  constructor
  all_goals
    apply (e ω).reward_limit h₀ (Epochs.occupation_mono _) (fun _ => measureReal_nonneg) hm ht'
    apply hr.congr
    intro n
  · rw [((e ω).recurrence_occupation_at_epochs h₀ hx n).1]
    simp only [gap, Function.comp_apply, g]
  · rw [((e ω).recurrence_occupation_at_epochs h₀ hx n).2]
    simp only [gap, Function.comp_apply, g]

end LeanQueueingTheory.ContinuousTime.EquilibriumInterval
