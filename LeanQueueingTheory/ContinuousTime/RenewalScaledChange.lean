import LeanQueueingTheory.ContinuousTime.RenewalBiasLimit

/-! # First-order change of gap law for a linearly growing renewal reward -/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Filter Set
open scoped ENNReal MeasureTheory Topology

theorem scaled_change_of_law (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ac : ν ≪ μ) (hn : ∀ᵐ x ∂μ, 0 ≤ x) (J : ℝ → ℝ)
    (hu : UniformContinuous (fun t => J t / horizonScale t))
    {B : ℝ} (bound : ∀ t, |J t/horizonScale t| ≤ B)
    (eq : Tendsto (fun t => (J t-∫ y, J (t-y) ∂μ)/horizonScale t) atTop (𝓝 0)) :
    Tendsto (fun t => (J t-∫ y, J (t-y) ∂ν)/horizonScale t) atTop (𝓝 0) := by
  let f := fun t => J t / horizonScale t
  have mf : Continuous f := hu.continuous
  have hs : Continuous horizonScale := continuous_const.add (continuous_id.max continuous_const)
  have eJ (t) : J t = f t*horizonScale t := (div_mul_cancel₀ _ (horizonScale_pos t).ne').symm
  have mJ : Continuous J := (mf.mul hs).congr (fun t => (eJ t).symm)
  let E := fun (M : Measure ℝ) (t : ℝ) => ∫ u, f (t-u)*(horizonScale (t-u)/horizonScale t-1) ∂M
  have error (M : Measure ℝ) [IsProbabilityMeasure M] (nn : ∀ᵐ x ∂M, 0 ≤ x) :
      Tendsto (E M) atTop (𝓝 0) := scaled_delay_error M nn mf bound
  have ident (M : Measure ℝ) [IsProbabilityMeasure M] (nn : ∀ᵐ x ∂M, 0 ≤ x) (t : ℝ) :
      f t - (∫ u, f (t-u) ∂M) = (J t-(∫ u, J (t-u) ∂M))/horizonScale t + E M t := by
    have iF : Integrable (fun u => f (t-u)) M := (integrable_const B).mono'
      (mf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (ae_of_all _ fun u => bound _)
    have iJ : Integrable (fun u => J (t-u)) M := (integrable_const (B*horizonScale t)).mono'
      (mJ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (nn.mono fun u h => by
        rw [Real.norm_eq_abs,eJ,abs_mul,abs_of_pos (horizonScale_pos _)]
        exact mul_le_mul (bound _) (add_le_add_right (max_le_max_right _ (sub_le_self _ h)) _)
          (horizonScale_pos _).le ((abs_nonneg _).trans (bound 0)))
    have iden (u : ℝ) : f (t-u)*(horizonScale (t-u)/horizonScale t-1) =
        J (t-u)/horizonScale t-f (t-u) := by rw [eJ (t-u)]; ring
    dsimp only [E]
    simp_rw [iden]
    rw [integral_sub (iJ.div_const _) iF, integral_div]
    change J t/horizonScale t - _ = _
    ring
  have first : Tendsto (fun t => f t - ∫ u, f (t-u) ∂μ) atTop (𝓝 0) := by
    simp_rw [ident μ hn]
    simpa using eq.add (error μ hn)
  have h := (harmonic_change_of_law μ ν ac hu bound first).sub (error ν (ac.ae_le hn))
  simp only [sub_zero] at h
  apply h.congr
  intro t
  rw [ident ν (ac.ae_le hn), add_sub_cancel_right]

end LeanQueueingTheory.ContinuousTime.Renewal
