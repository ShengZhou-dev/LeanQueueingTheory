import LeanQueueingTheory.Probability.EffectiveBandwidth
import LeanQueueingTheory.Queue.MM1Delay
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # Fixed excursion lower bounds and the adjustment coefficient (§8.2)

The variational proof uses extended real suprema so nonmaximizing tilts
may have unbounded objective. At a finite adjustment root, a supporting
slope above capacity gives an explicit optimal excursion duration.
-/
namespace LeanQueueingTheory.Probability.LargeDeviations
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal

/-- Sampling the excursion of length ceil(qx) gives a lower bound for
the overflow event. The round-up is required for nonintegral durations. -/
theorem excursion_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Ω → ℝ)
    {q x C : ℝ} (hq : 0 < q) (hx : 0 < x) :
    P {ω | ((⌈q*x⌉₊ : ℕ):ℝ)*(C+1/x) ≤ A ⌈q*x⌉₊ ω} ≤
      P (⋃ n : ℕ, {ω | 0 < n ∧ q ≤ A n ω-C*n}) := by
  apply measure_mono
  intro ω h
  apply mem_iUnion.mpr
  refine ⟨⌈q*x⌉₊, Nat.ceil_pos.mpr (mul_pos hq hx),?_⟩
  have hceil := Nat.le_ceil (q*x)
  have hdiv := (le_div_iff₀ hx).mpr hceil
  change ((⌈q*x⌉₊ : ℕ):ℝ)*(C+1/x) ≤ A ⌈q*x⌉₊ ω at h
  rw [mul_add,mul_one_div] at h
  linarith

noncomputable def durationCost (L : ℝ → ℝ) (C x : ℝ) : EReal :=
  ⨆ θ : {θ : ℝ // 0 ≤ θ}, ((θ.val*(C*x+1) - x*L θ.val : ℝ) : EReal)

/-- Primal/dual equality at a finite regular crossing. The subgradient
inequality is global on the nonnegative exponential-moment domain. -/
theorem optimal_duration (L : ℝ → ℝ) {C γ m : ℝ} (hγ : 0 < γ)
    (root : L γ = C*γ) (hm : C < m)
    (support : ∀ θ, 0 ≤ θ → L γ + m*(θ-γ) ≤ L θ) :
    (⨅ x : {x : ℝ // 0 < x}, durationCost L C x) = (γ : EReal) ∧
    durationCost L C (m-C)⁻¹ = (γ : EReal) := by
  have bound (x : ℝ) : (γ : EReal) ≤ durationCost L C x := by
    unfold durationCost
    have h := le_iSup (fun θ : {θ : ℝ // 0 ≤ θ} => ((θ.val*(C*x+1)-x*L θ.val : ℝ) : EReal)) ⟨γ,hγ.le⟩
    simpa only [root,show γ*(C*x+1)-x*(C*γ)=γ by ring] using h
  have hm' := sub_pos.mpr hm
  have best : durationCost L C (m-C)⁻¹ = (γ : EReal) := by
    refine le_antisymm (iSup_le fun θ => ?_) (bound _)
    apply EReal.coe_le_coe_iff.mpr
    have h := support θ θ.property
    rw [root] at h
    have he : (m-C)⁻¹*(m-C) = 1 := inv_mul_cancel₀ hm'.ne'
    nlinarith [mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm'.le),
      congrArg (fun a : ℝ => a*(θ.val-γ)) he]
  refine ⟨le_antisymm ?_ (le_iInf fun x => bound x),best⟩
  exact (iInf_le (fun x : {x : ℝ // 0 < x} => durationCost L C x) ⟨_,inv_pos.mpr hm'⟩).trans best.le

/-- Exact continuous-time waiting exponent for the M/M/1 specialization.
The atom at zero contributes a multiplicative rho to the positive tail. -/
theorem mm1_waiting_exponent (r : MM1.Rates) (ha : 0 < r.arrival) :
    Tendsto (fun t : ℝ≥0 => log (((poissonMeasure (MM1.clock r t)).prod (MM1.distribution r)).real
      {z : ℕ × ℕ | z.1 + 1 ≤ z.2}) / (t : ℝ)) atTop (𝓝 (-(r.service-r.arrival))) := by
  have hr : 0 < r.rho := div_pos ha r.service_pos
  have hc : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h := (tendsto_const_nhds (x := log r.rho)).div_atTop hc
  have e := h.sub_const (r.service-r.arrival)
  simp only [zero_sub] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with t ht
  rw [MM1.clock_tail r t 1,pow_one,Real.log_mul hr.ne' (Real.exp_pos _).ne',Real.log_exp]
  field_simp [show (t:ℝ) ≠ 0 from (show (0:ℝ)<t from ht).ne']; ring

theorem mm1_population_exponent (r : MM1.Rates) (ha : 0 < r.arrival) :
    Tendsto (fun n : ℕ => log ((MM1.distribution r).real (Ici n))/(n : ℝ))
      atTop (𝓝 (-log (r.service/r.arrival))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [MM1.stationary_tail,Real.log_pow]
  have hρ : log r.rho = -log (r.service/r.arrival) := by
    rw [MM1.Rates.rho,Real.log_div ha.ne' r.service_pos.ne',Real.log_div r.service_pos.ne' ha.ne']; ring
  rw [hρ]; field_simp

end LeanQueueingTheory.Probability.LargeDeviations
