import LeanQueueingTheory.Probability.CramerSample

/-! # The closed-set upper bound in Cramér's theorem -/
namespace LeanQueueingTheory.Probability.LargeDeviations.Cramer
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private def zeroTilt (μ : Measure ℝ) [IsProbabilityMeasure μ] : Tilt μ := ⟨0,by simp⟩

private theorem two_rays {F : Set ℝ} (hF : IsClosed F) {b : ℝ} (hb : 0 < b)
    (gap : ∀ x ∈ F, (b : EReal) < rate id μ x) :
    ∃ l r : Tilt μ, F ⊆ halfspace μ l b ∪ halfspace μ r b := by
  have sep (x : ℝ) (hx : x ∈ F) : ∃ θ : Tilt μ, b < θ.val*x-cgf id μ θ := by
    obtain ⟨θ,hθ⟩ := lt_iSup_iff.mp (gap x hx)
    exact ⟨θ,EReal.coe_lt_coe_iff.mp hθ⟩
  obtain ⟨m,hm⟩ := exists_center (μ := μ) hb
  have left : ∃ θ : Tilt μ, F ∩ Iic m ⊆ halfspace μ θ b := by
    by_cases hn : (F ∩ Iic m).Nonempty
    · let x := sSup (F ∩ Iic m)
      have best := (hF.inter isClosed_Iic).isGreatest_csSup hn ⟨m,fun _ h => h.2⟩
      obtain ⟨θ,ht⟩ := sep x best.1.1
      have neg : θ.val ≤ 0 := by
        by_contra! h
        linarith [hm θ,mul_le_mul_of_nonneg_left (show x ≤ m from best.1.2) h.le]
      exact ⟨θ,fun y hy => lt_of_lt_of_le ht (sub_le_sub_right
        (mul_le_mul_of_nonpos_left (best.2 hy) neg) _)⟩
    · exact ⟨zeroTilt μ,fun _ h => (hn ⟨_,h⟩).elim⟩
  have right : ∃ θ : Tilt μ, F ∩ Ici m ⊆ halfspace μ θ b := by
    by_cases hn : (F ∩ Ici m).Nonempty
    · let x := sInf (F ∩ Ici m)
      have best := (hF.inter isClosed_Ici).isLeast_csInf hn ⟨m,fun _ h => h.2⟩
      obtain ⟨θ,ht⟩ := sep x best.1.1
      have pos : 0 ≤ θ.val := by
        by_contra! h
        linarith [hm θ,mul_le_mul_of_nonpos_left (show m ≤ x from best.1.2) h.le]
      exact ⟨θ,fun y hy => lt_of_lt_of_le ht (sub_le_sub_right
        (mul_le_mul_of_nonneg_left (best.2 hy) pos) _)⟩
    · exact ⟨zeroTilt μ,fun _ h => (hn ⟨_,h⟩).elim⟩
  obtain ⟨l,hl⟩ := left
  obtain ⟨r,hr⟩ := right
  exact ⟨l,r,fun y hy => (le_total y m).elim (fun h => Or.inl (hl ⟨hy,h⟩))
    (fun h => Or.inr (hr ⟨hy,h⟩))⟩

/-- Closed-set Cramér bound for an arbitrary real probability law, including
unbounded closed sets and infinite rates. -/
theorem closed_upper (B : Set ℝ) :
    limsup (fun n : ℕ => logScale (prob μ n B) n) atTop ≤
      -(⨅ x : closure B, rate id μ x) := by
  apply EReal.le_of_forall_lt_iff_le.mp
  intro a ha
  apply logScale_limsup (c := log 2) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [prob,exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),←ofReal_measureReal (μ := sample μ n)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : 0 ≤ a
  · exact (measureReal_le_one).trans (by nlinarith [Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) h)])
  · have gap (x : ℝ) (hx : x ∈ closure B) : ((-a:ℝ):EReal) < rate id μ x := by
      rw [EReal.coe_neg]
      exact (EReal.neg_lt_comm.mp ha).trans_le (iInf_le (fun y : closure B => rate id μ y) ⟨x,hx⟩)
    obtain ⟨l,r,cover⟩ := two_rays isClosed_closure (neg_pos.mpr (lt_of_not_ge h)) gap
    have sub := Set.preimage_mono (f := average n) (subset_closure.trans cover)
    apply (measureReal_mono sub).trans
    rw [Set.preimage_union]
    apply (measureReal_union_le _ _).trans
    have hl := halfspace_bound l hn (-a)
    have hr := halfspace_bound r hn (-a)
    rw [neg_mul_neg] at hl hr
    linarith

end
end LeanQueueingTheory.Probability.LargeDeviations.Cramer
