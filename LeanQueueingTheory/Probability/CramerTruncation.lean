import LeanQueueingTheory.Probability.CramerSample
import Mathlib.Probability.Moments.Tilted

/-! # Compact exponential tilts for the open-set Cramér bound

A quadratic penalty on the tilt puts the tilted mean near the target.
Truncation and minimization take place on compact intervals, including
when the full cumulant function has a nondifferentiable endpoint.
-/
namespace LeanQueueingTheory.Probability.LargeDeviations.Cramer
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
abbrev cut (μ : Measure ℝ) (n : ℕ) := μ.restrict (box n)

theorem cut_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (t : ℝ) :
    Integrable (fun u : ℝ => exp (t*u)) (cut μ n) :=
  integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
    (ae_restrict_mem (s := box n) measurableSet_Icc)

theorem cut_domain (n : ℕ) (t : ℝ) : t ∈ interior (integrableExpSet id (cut μ n)) := by
  rw [show integrableExpSet id (cut μ n) = univ from eq_univ_of_forall (cut_integrable μ n),
    interior_univ]
  trivial

theorem of_cut_mgf_le {t a : ℝ} (h : ∀ n, mgf id (cut μ n) t ≤ exp a) :
    Integrable (fun u : ℝ => exp (t*u)) μ ∧ cgf id μ t ≤ a := by
  let f := fun u : ℝ => ENNReal.ofReal (exp (t*u))
  have all : (∫⁻ u, f u ∂μ) ≤ ENNReal.ofReal (exp (a)) := by
    have e := setLIntegral_iUnion_of_directed (μ := μ) f box_mono.directed_le
    rw [boxes_cover,Measure.restrict_univ] at e
    rw [e]
    apply iSup_le
    intro n
    rw [←ofReal_integral_eq_lintegral_ofReal (cut_integrable μ n t) (ae_of_all _ (fun _ => (exp_pos _).le))]
    exact ENNReal.ofReal_le_ofReal (h n)
  have hi : Integrable (fun u : ℝ => exp (t*u)) μ :=
    ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => (exp_pos _).le))).mpr
      (all.trans_lt ENNReal.ofReal_lt_top)⟩
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => (exp_pos _).le))
  change ENNReal.ofReal (mgf id μ t) = _ at he
  change _ = ∫⁻ u, f u ∂μ at he
  rw [←he,←exp_cgf (X := id) hi] at all
  have le := Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp all)
  exact ⟨hi,le⟩

private theorem some_cut {x b : ℝ} (hb : (b:EReal) < -rate id μ x) (t : ℝ) :
    ∃ n, exp (b+t*x) < mgf id (cut μ n) t := by
  by_contra! h
  obtain ⟨hi,le⟩ := of_cut_mgf_le h
  have cost := fenchel_bound (X := id) hi x
  have hn := hb.trans_le (EReal.neg_strictAnti.antitone cost)
  rw [←EReal.coe_neg,EReal.coe_lt_coe_iff] at hn
  linarith

/-- Uniform truncation on a compact interval of tilts. -/
theorem compact_cut {x b : ℝ} (hb : (b:EReal) < -rate id μ x) (T : ℝ) :
    ∃ n, ∀ t ∈ Icc (-T) T, exp (b+t*x) < mgf id (cut μ n) t := by
  let U := fun n => {t : ℝ | exp (b+t*x) < mgf id (cut μ n) t}
  have isOpenU (n) : IsOpen (U n) :=
    isOpen_lt (by fun_prop) (continuous_mgf (X := id) (cut_integrable μ n))
  have cov : Icc (-T) T ⊆ ⋃ n, U n := fun t _ => mem_iUnion.mpr (some_cut hb t)
  obtain ⟨J,hJ⟩ := isCompact_Icc.elim_finite_subcover U isOpenU cov
  refine ⟨J.sup id,fun t ht => ?_⟩
  obtain ⟨k,hk,hkt⟩ := mem_iUnion₂.mp (hJ ht)
  apply hkt.trans_le
  exact integral_mono_measure (Measure.restrict_mono (box_mono (Finset.le_sup (f := id) hk)) le_rfl)
    (ae_of_all _ (fun _ => (exp_pos _).le)) (cut_integrable μ _ t)

/-- A bounded tilt with a prescribed accuracy in mean and strictly better
log likelihood at the tilted mean than the requested lower exponent. -/
theorem near_tilt {x b ε : ℝ} (hb : (b:EReal) < -rate id μ x) (hε : 0 < ε) :
    ∃ (n : ℕ) (t y : ℝ), cut μ n ≠ 0 ∧
      y = deriv (cgf id (cut μ n)) t ∧ |y-x| < ε ∧ b < cgf id (cut μ n) t - t*y := by
  have bn : b < 0 := by
    have hz := EReal.neg_strictAnti.antitone (rate_nonneg id μ x)
    simpa using hb.trans_le hz
  let T := (2-2*b)/ε
  let d := ε/T
  have hT : 0 < T := div_pos (by linarith) hε
  have hd : 0 < d := div_pos hε hT
  have dT : d*T = ε := div_mul_cancel₀ _ hT.ne'
  have scale : d*T^2/2 = 1-b := by
    rw [sq,←mul_assoc,dT]
    dsimp [T]; field_simp
  obtain ⟨n,hn⟩ := compact_cut hb T
  have zero : (0:ℝ) ∈ Icc (-T) T := ⟨by linarith,hT.le⟩
  have nz : cut μ n ≠ 0 := by
    intro h
    have hh := hn 0 zero
    simp only [h,mgf_zero_measure,Pi.zero_apply] at hh
    linarith [exp_pos (b+0*x)]
  let : NeZero (cut μ n) := ⟨nz⟩
  let L := cgf id (cut μ n)
  let F := fun t => L t - t*x + d*t^2/2
  have lower (t) (ht : t ∈ Icc (-T) T) : b < L t - t*x := by
    have hh := hn t ht
    rw [←exp_cgf (X := id) (cut_integrable μ n t),Real.exp_lt_exp] at hh
    dsimp [L]; linarith
  have derivative (t : ℝ) : HasDerivAt F (deriv L t - x + d*t) t := by
    have der := (analyticAt_cgf (cut_domain (μ := μ) n t)).differentiableAt.hasDerivAt
    convert! ((der.sub ((hasDerivAt_id t).mul_const x)).add
      ((((hasDerivAt_id t).pow 2).const_mul d).div_const 2)) using 1
    simp [L]; ring
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,zero⟩
    ((continuous_iff_continuousAt.mpr (fun z => (derivative z).continuousAt)).continuousOn)
  have F0 : F 0 ≤ 0 := by
    have m : (cut μ n).real univ ≤ 1 := by
      simpa only [measureReal_def,Measure.restrict_apply_univ] using (measureReal_le_one (μ := μ) (s := box n))
    simpa [F,L,cgf] using Real.log_nonpos (measureReal_nonneg (μ := cut μ n) (s := univ)) m
  have bound := (hmin zero).trans F0
  have edge (u : ℝ) (hu : u ∈ Icc (-T) T) (hu' : u^2 = T^2) : 0 < F u := by
    dsimp [F]; rw [hu',scale]; linarith [lower u hu]
  have left : -T < t := lt_of_le_of_ne ht.1 (by
    rintro rfl; exact (not_lt.mpr bound) (edge _ ht (neg_sq _)))
  have right : t < T := lt_of_le_of_ne ht.2 (by
    rintro rfl; exact (not_lt.mpr bound) (edge _ ht rfl))
  have loc := hmin.isLocalMin (Icc_mem_nhds left right)
  have slope := (derivative t).deriv.symm.trans loc.deriv_eq_zero
  refine ⟨n,t,deriv L t,nz,rfl,?_,?_⟩
  · rw [show deriv L t-x = -(d*t) by linarith,abs_neg,abs_mul,abs_of_pos hd,←dT]
    exact mul_lt_mul_of_pos_left (abs_lt.mpr ⟨left,right⟩) hd
  · have diff : deriv L t = x-d*t := by linarith
    rw [diff]; change b < L t - t*(x-d*t)
    nlinarith [lower t ht,mul_nonneg hd.le (sq_nonneg t)]

end
end LeanQueueingTheory.Probability.LargeDeviations.Cramer
