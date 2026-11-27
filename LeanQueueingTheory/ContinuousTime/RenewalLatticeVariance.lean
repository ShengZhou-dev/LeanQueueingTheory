import LeanQueueingTheory.ContinuousTime.RenewalDispersion
import LeanQueueingTheory.ContinuousTime.RenewalRecurrence

/-! # A stationary unit-gap counterexample to the variance derivative limit

The first delay is uniform on one period. In every open unit cell the count
is an integer plus a Bernoulli variable. Its variance has two different
derivative limits along sequences of increasing horizons.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal.UnitGap

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal Topology

noncomputable def phase : Measure ℝ := volume.restrict (Ico 0 1)
instance : IsProbabilityMeasure phase := ⟨by simp [phase]⟩

theorem equilibrium_delay : EquilibriumInterval.residualLaw (Measure.dirac 1) = phase := by
  rw [residual_density _ (by simp) (integrable_dirac enorm_lt_top) (by simp)]
  have density : survivalDensity (Measure.dirac 1) = (Ico (0 : ℝ) 1).indicator 1 := by
    funext u
    by_cases h : 0 ≤ u <;> by_cases h' : u < 1 <;>
      simp [survivalDensity, indicator_apply, Measure.dirac_apply' _ measurableSet_Ioi, h, h']
  simp [density, withDensity_indicator_one measurableSet_Ico, phase]

def epochs (u : ℝ) : Epochs where
  time n := u+n
  ordered := fun _ _ h => add_lt_add_right (Nat.cast_lt.mpr h) _
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t-u)
    exact ⟨n, by linarith⟩

private def gap (n : ℕ) (u : ℝ) : ℝ := if n = 0 then u else 1

private theorem independent : iIndepFun gap phase := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s A _
  by_cases h : ∀ i ∈ s, i ≠ 0 → (1 : ℝ) ∈ A i
  · have pre (i) (hi : i ∈ s) (hne : i ≠ 0) : gap i ⁻¹' A i = univ := by
      ext; simp [gap, hne, h i hi hne]
    by_cases hz : 0 ∈ s
    · have inter : (⋂ i ∈ s, gap i ⁻¹' A i) = gap 0 ⁻¹' A 0 := by
        ext u
        simp only [mem_iInter]
        constructor
        · exact fun H => H 0 hz
        · intro H i hi
          by_cases e : i=0
          · subst i; exact H
          · rw [pre i hi e]; trivial
      rw [inter, Finset.prod_eq_single 0 (fun i hi hne => by simp [pre i hi hne]) (by simp [hz])]
    · have e (i) (hi : i ∈ s) := pre i hi (fun he => hz (he ▸ hi))
      rw [show (⋂ i ∈ s, gap i ⁻¹' A i) = univ by
        apply univ_subset_iff.mp
        intro u _
        apply mem_iInter₂.mpr
        intro i hi
        rw [e i hi]; trivial, measure_univ]
      exact (Finset.prod_eq_one fun i hi => by simp [e i hi]).symm
  · push Not at h
    obtain ⟨i,hi,hn,hfail⟩ := h
    have empty : gap i ⁻¹' A i = ∅ := by ext; simp [gap, hn, hfail]
    rw [show (⋂ j ∈ s, gap j ⁻¹' A j) = ∅ by
      apply subset_empty_iff.mp; exact (iInter_subset_of_subset i (iInter_subset_of_subset hi (by rw [empty]))),
      measure_empty, Finset.prod_eq_zero hi (by rw [empty, measure_empty])]

noncomputable def stream : DelayedStream phase (EquilibriumInterval.residualLaw (Measure.dirac 1))
    (Measure.dirac 1) where
  epochs := epochs
  gap := gap
  measurable_epochs _ := measurable_id.add measurable_const
  measurable_gap n := by
    cases n with
    | zero => exact measurable_id
    | succ n => exact measurable_const
  independent := independent
  first := by rw [equilibrium_delay]; exact HasLaw.id
  later n := ⟨measurable_const.aemeasurable, by change phase.map (fun _ => (1:ℝ)) = _; simp⟩
  cumulative n := ae_of_all _ fun u => by simp [epochs, Finset.sum_range_succ', gap, add_comm]

/-- The count at `k+s` under phase `u` includes the arrival at the right endpoint. -/
theorem count_cell (k : ℕ) {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (epochs u).count (k+s) = if u ≤ s then k+1 else k := by
  let N := (epochs u).count (k+s)
  have next : (k:ℝ)+s < u+N := ((epochs u).count_le (k+s) N).mp le_rfl
  split_ifs with h
  · apply le_antisymm ((epochs u).count_le _ _ |>.mpr (by
      change (k:ℝ)+s < u+(k+1 : ℕ); push_cast; linarith [hs.2, hu.1]))
    by_contra! e
    have : (N:ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
    linarith
  · apply le_antisymm ((epochs u).count_le _ _ |>.mpr (by change (k:ℝ)+s < u+k; linarith))
    by_contra! e
    have : (N:ℝ)+1 ≤ k := by exact_mod_cast (show N+1 ≤ k by omega)
    linarith [hu.2, hs.1]

noncomputable def countVariance (t : ℝ) := variance (fun u => ((epochs u).count t : ℝ)) phase

theorem variance_cell (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    countVariance (k+s) = s*(1-s) := by
  let Z : ℝ → ℝ := (Iic s).indicator (fun _ => 1)
  have hu : ∀ᵐ u ∂phase, u ∈ Ioo (0:ℝ) 1 := by
    rw [phase, ← restrict_Ioo_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ioo
  have e : (fun u => ((epochs u).count (k+s) : ℝ)) =ᵐ[phase] fun u => (k:ℝ)+Z u := by
    filter_upwards [hu] with u hu
    by_cases h : u ≤ s <;> simp [count_cell k hs hu, h, Z]
  have p : (∫ u, Z u ∂phase) = s := by
    rw [integral_indicator_const 1 measurableSet_Iic, smul_eq_mul, mul_one, measureReal_def,
      phase, Measure.restrict_apply measurableSet_Iic]
    have eq : Iic s ∩ Ico 0 1 = Icc 0 s := by ext u; simp; grind
    rw [eq, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hs.1.le]
  have lp : MemLp Z 2 phase := memLp_indicator_const 2 measurableSet_Iic 1 (.inr (measure_ne_top _ _))
  have sq : Z^2 = Z := by ext u; by_cases h : u ≤ s <;> simp [Z,h]
  rw [countVariance, variance_congr e, variance_const_add lp.aestronglyMeasurable,
    variance_eq_sub lp, sq, p]
  ring

theorem variance_derivative (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv countVariance (k+s) = 1-2*s := by
  let F := fun x : ℝ => (x-k)*(1-(x-k))
  have e : countVariance =ᶠ[𝓝 ((k:ℝ)+s)] F := by
    filter_upwards [Ioo_mem_nhds (show (k:ℝ) < (k:ℝ)+s by linarith [hs.1])
      (show (k:ℝ)+s < (k:ℝ)+1 by linarith [hs.2])] with x hx
    convert! variance_cell k (s := x-k) ⟨by linarith [hx.1], by linarith [hx.2]⟩ using 2
    ring
  have D := (hasDerivAt_id ((k:ℝ)+s)).sub_const (k:ℝ)
  have H := D.mul ((hasDerivAt_const ((k:ℝ)+s) (1:ℝ)).sub D)
  rw [e.deriv_eq]
  change deriv (fun x : ℝ => (x-k)*(1-(x-k))) _ = _
  convert! H.deriv using 1
  simp
  ring

/-- The intermediate derivative limit in (2.2.10) fails even though the
equilibrium renewal has bounded gaps and admits every moment. -/
theorem no_variance_derivative_limit : ¬ ∃ L, Tendsto (deriv countVariance) atTop (𝓝 L) := by
  apply Epochs.no_limit_two_offsets _ (u := 1/4) (v := 3/4) (a := 1/2) (b := -1/2) (by norm_num)
  · intro k; rw [variance_derivative k (by constructor <;> norm_num)]; norm_num
  · intro k; rw [variance_derivative k (by constructor <;> norm_num)]; norm_num

end LeanQueueingTheory.ContinuousTime.Renewal.UnitGap
