import LeanQueueingTheory.Probability.CramerChangeMeasure
import LeanQueueingTheory.Probability.BandwidthLimits

/-! # Supporting lines for truncated and untruncated cumulants -/
namespace LeanQueueingTheory.Probability.LargeDeviations.Cramer
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem mean_support (hi : Integrable id μ) (s : Tilt μ) :
    s.val*(∫ u, u ∂μ) ≤ cgf id μ s := by
  apply Real.exp_le_exp.mp
  rw [exp_cgf (X := id) s.property,← integral_const_mul]
  exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (ae_of_all _ (fun _ => trivial))
    (hi.const_mul _) s.property

/-- The mean of a compact exponential tilt gives a global affine support
inequality for every tilt in the full, possibly one-sided, moment domain. -/
theorem cut_support (k : ℕ) (nz : cut μ k ≠ 0) (t : ℝ) :
    ∃ y : ℝ, rate id μ y ≤ ((t*y-cgf id (cut μ k) t : ℝ):EReal) := by
  let ν := tiltedCut μ k t
  let : NeZero (cut μ k) := ⟨nz⟩
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (cut_integrable μ k t)
  let y := ∫ u, u ∂ν
  have lp : MemLp id 2 ν := memLp_tilted_mul (cut_domain (μ := μ) k t) 2
  refine ⟨y,iSup_le fun s => EReal.coe_le_coe_iff.mpr ?_⟩
  have avail : Integrable (fun u : ℝ => exp ((s.val-t)*u)) ν :=
    integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
      ((tilted_absolutelyContinuous (cut μ k) (fun z => t*z)).ae_le
        (ae_restrict_mem (μ := μ) (s := box k) measurableSet_Icc))
  have j := mean_support (lp.integrable one_le_two) (⟨s.val-t,avail⟩ : Tilt ν)
  change (s.val-t)*y ≤ cgf id ν (s.val-t) at j
  have prod (u : ℝ) : exp (t*u)/mgf id (cut μ k) t * exp ((s.val-t)*u) =
      exp (s.val*u)/mgf id (cut μ k) t := by
    rw [div_mul_eq_mul_div,←Real.exp_add]; congr 2; ring
  have mg : mgf id ν (s.val-t) = mgf id (cut μ k) s / mgf id (cut μ k) t := by
    change (∫ u, exp ((s.val-t)*u) ∂(cut μ k).tilted (fun u => t*id u)) = _
    rw [integral_tilted_mul_eq_mgf (X := id)]
    simp only [id_eq,smul_eq_mul,prod,integral_div]; rfl
  have le : mgf id (cut μ k) s ≤ mgf id μ s :=
    setIntegral_le_integral s.property (ae_of_all _ (fun _ => (exp_pos _).le))
  have pos (a : ℝ) := mgf_pos' nz (X := id) (cut_integrable μ k a)
  unfold cgf at j ⊢
  rw [mg,Real.log_div (pos _).ne' (pos _).ne'] at j
  linarith [Real.log_le_log (pos _) le]

/-- Every interior point of a weakly feasible positive tilt is strictly
feasible if the traffic mean lies below capacity. This also treats a finite
moment-domain endpoint at which the cumulant just touches the capacity line. -/
theorem strict_before {C t s : ℝ} (stable : (∫ u, u ∂μ) < C) (ht : Integrable (fun u : ℝ => exp (t*u)) μ)
    (weak : cgf id μ t ≤ t*C) (hs : 0 < s) (hst : s < t) : cgf id μ s < s*C := by
  let r := s/t
  have tp := hs.trans hst
  have rp : 0 < r := div_pos hs tp
  have rp' : r < 1 := (div_lt_one tp).mpr hst
  have iS := integrable_exp_mul_of_nonneg_of_le (X := id) ht hs.le hst.le
  let f := fun a u : ℝ => exp (a*(u-C))
  have integ (a : ℝ) (h : Integrable (fun u : ℝ => exp (a*u)) μ) : Integrable (f a) μ := by
    simpa [f,mul_sub,exp_sub,div_eq_mul_inv] using h.mul_const (exp (a*C))⁻¹
  have integ_eq (a : ℝ) : (∫ u, f a u ∂μ) = mgf id μ a /exp (a*C) := by simp [f,mgf,mul_sub,exp_sub,integral_div]
  have hiT := integ t ht
  let g := fun u => (1-r)+r*f t u
  have ig : Integrable g μ := (integrable_const _).add (hiT.const_mul _)
  have gt (u : ℝ) (h : u ≠ C) : f s u < g u := by
    have ineq := strictConvexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (t*(u-C)))
      (Ne.symm (mul_ne_zero tp.ne' (sub_ne_zero.mpr h))) (sub_pos.mpr rp') rp (sub_add_cancel _ _)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at ineq
    have e : r*(t*(u-C))=s*(u-C) := by dsimp [r]; field_simp
    rwa [e] at ineq
  have le (u) : f s u ≤ g u := by
    by_cases e : u=C
    · simp [e,f,g]
    · exact (gt _ e).le
  have sg := integral_mono (integ s iS) ig le
  have lt : (∫ u, f s u ∂μ) < ∫ u, g u ∂μ := by
    apply lt_of_le_of_ne sg
    intro eq
    have ae := (integral_eq_iff_of_ae_le (integ s iS) ig (ae_of_all _ le)).mp eq
    have const : (fun u : ℝ => u) =ᵐ[μ] fun _ => C := ae.mono (fun u h => by
      by_contra hne; exact (gt u hne).ne h)
    have me := integral_congr_ae const
    simp only [integral_const,probReal_univ,one_smul] at me
    exact stable.ne me
  have wt : mgf id μ t / exp (t*C) ≤ 1 := by
    rw [div_le_one (exp_pos _),←exp_cgf (X := id) ht,Real.exp_le_exp]; exact weak
  have ge : (∫ u, g u ∂μ) ≤ 1 := by
    dsimp [g]
    rw [integral_add (integrable_const _) (hiT.const_mul _),integral_const_mul,integ_eq,integral_const,probReal_univ,one_smul]
    nlinarith [mul_le_mul_of_nonneg_left wt rp.le]
  have h := lt.trans_le ge
  rw [integ_eq,div_lt_one (exp_pos _),←exp_cgf (X := id) iS,Real.exp_lt_exp] at h
  exact h

end
end LeanQueueingTheory.Probability.LargeDeviations.Cramer
