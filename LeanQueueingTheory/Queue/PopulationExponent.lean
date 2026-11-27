import LeanQueueingTheory.Queue.PopulationTransform

/-! # The queue-length tail of a GI/GI/1 FCFS history sampled at an independent age -/
namespace LeanQueueingTheory.Queue.GIGITail
open MeasureTheory ProbabilityTheory Set Filter Real
open LeanQueueingTheory.Probability.LargeDeviations
open scoped ENNReal NNReal Topology
noncomputable section
variable {V U : Measure ℝ≥0} [IsProbabilityMeasure V] [IsProbabilityMeasure U]

private theorem upper_count (A : Measure ℝ≥0) [IsProbabilityMeasure A] {t : ℝ}
    (ht : Feasible (netLaw V U) 0 t) : ∃ c : ℝ, ∀ n : ℕ,
    snapshot A V U (Ici ((n+1:ℕ):ℝ≥0∞)) ≤ ENNReal.ofReal (exp (c+(n:ℝ)*clockCGF U (-t))) := by
  obtain ⟨c,hc⟩ := late_upper ht
  refine ⟨c+clockCGF A (-t),fun n => ?_⟩
  rw [snapshot_tail,←snapshot_laplace (V := V) (U := U) A c ht.1]
  exact lintegral_mono (fun a => lintegral_mono (fun v => hc ((a:ℝ)+span v)))

/-- The stationary-history count is finite almost surely as soon as one
strictly feasible positive tilt exists. -/
theorem snapshot_finite (A : Measure ℝ≥0) [IsProbabilityMeasure A] {t : ℝ}
    (ht : Feasible (netLaw V U) 0 t) : snapshot A V U {∞} = 0 := by
  obtain ⟨c,upper⟩ := upper_count A ht
  obtain ⟨pos,moment,strict⟩ := (feasible_net t).mp ht
  have one : 1 ≤ mgf NNReal.toReal V t := by
    calc
      (1:ℝ) = ∫ _ : ℝ≥0, (1:ℝ) ∂V := by simp
      _ ≤ _ := integral_mono (integrable_const _) moment (fun z => Real.one_le_exp (mul_nonneg pos.le z.coe_nonneg))
  have bn : clockCGF U (-t) < 0 := by
    have h : 0 ≤ clockCGF V t := Real.log_nonneg one
    linarith
  have vanish := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ c ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg bn)))
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto (by simpa only [ENNReal.ofReal_zero] using vanish)
  exact Eventually.of_forall (fun n => (measure_mono (show ({∞}:Set ℝ≥0∞) ⊆ Ici ((n+1:ℕ):ℝ≥0∞) from
    singleton_subset_iff.mpr (show ((n+1:ℕ):ℝ≥0∞) ≤ ∞ from le_top))).trans (upper n))

private theorem lower_count (A : Measure ℝ≥0) [IsProbabilityMeasure A] {t θ : ℝ} (hθ : 0 ≤ θ) (gt : θ < t)
    (stable : (∫ z, z ∂netLaw V U)<0) (adj : adjustment (netLaw V U) 0 = (θ:EReal)) :
    ∃ c : ℝ, ∀ n : ℕ, ENNReal.ofReal (exp (c+(n:ℝ)*clockCGF U (-t))) ≤
      snapshot A V U (Ici ((n+1:ℕ):ℝ≥0∞)) := by
  obtain ⟨c,hc⟩ := late_lower hθ gt stable adj
  refine ⟨c+clockCGF A (-t),fun n => ?_⟩
  rw [snapshot_tail,←snapshot_laplace (V := V) (U := U) A c (hθ.trans_lt gt)]
  exact lintegral_mono (fun a => lintegral_mono (fun v => hc ((a:ℝ)+span v)
    (add_nonneg a.coe_nonneg (Finset.sum_nonneg (fun i _ => (v i).2.coe_nonneg)))))

private theorem rounding_error {n q : ℝ} (h : |n-q| ≤ 2) (b : ℝ) :
    -2*|b| ≤ n*b-q*b ∧ n*b-q*b ≤ 2*|b| := by
  have e := abs_le.mp ((abs_mul (n-q) b).le.trans (mul_le_mul_of_nonneg_right h (abs_nonneg b)))
  constructor <;> linarith

/-- A tagged-customer tail, combined with the Laplace transform of the
intervening gaps, gives the population exponent at every real threshold. -/
theorem snapshot_exponent (A : Measure ℝ≥0) [IsProbabilityMeasure A]
    (hv : Integrable (fun z : ℝ≥0 => (z:ℝ)) V) (hu : Integrable (fun z : ℝ≥0 => (z:ℝ)) U)
    (stable : clockMean V < clockMean U) {θ : ℝ} (hθ : 0 < θ)
    (moment : Integrable (fun z : ℝ≥0 => exp (θ*(z:ℝ))) V)
    (root : clockCGF V θ + clockCGF U (-θ) = 0) :
    Tendsto (fun q : ℝ => logScale (snapshot A V U (Ici (ENNReal.ofReal q))) q) atTop
      (𝓝 ((-clockCGF V θ:ℝ):EReal)) := by
  have mean := (net_first hv hu).2.trans_lt (sub_neg.mpr stable)
  have pos := mgf_pos moment
  have negpos := mgf_pos (gap_exp (U := U) hθ.le)
  have intNet : Integrable (fun z : ℝ => exp (θ*z)) (netLaw V U) :=
    mgf_pos_iff.mp ((mgf_net (V := V) (U := U) θ).symm ▸ mul_pos pos negpos)
  have zero : cgf id (netLaw V U) θ = 0 := by
    simpa only [clockCGF,cgf,mgf_net,Real.log_mul pos.ne' negpos.ne'] using root
  have adj := adjustment_root hθ mean intNet zero
  have cont : ContinuousAt (fun t => clockCGF U (-t)) θ := by
    apply (analyticAt_cgf (X := NNReal.toReal) (μ := U) (v := -θ) ?_).continuousAt.comp continuous_neg.continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Iio_mem_nhds (neg_lt_zero.mpr hθ)] with s (hs : s < 0)
    change Integrable (fun z : ℝ≥0 => exp (s*(z:ℝ))) U
    simpa only [neg_neg] using (gap_exp (U := U) (t := -s) (by linarith))
  rw [show -clockCGF V θ = clockCGF U (-θ) by linarith]
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · apply le_of_tendsto (EReal.tendsto_coe.mpr (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi θ))))
    filter_upwards [self_mem_nhdsWithin] with t (ht : θ < t)
    obtain ⟨c,hc⟩ := lower_count A hθ.le ht mean adj
    let b := clockCGF U (-t)
    apply logScale_liminf (b := b) (c := c-2*|b|) tendsto_id
    filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
    let n := ⌊q⌋₊
    have nlo := Nat.floor_le (by linarith : 0 ≤ q)
    have nhi := Nat.lt_floor_add_one q
    have err := (rounding_error (n := (n:ℝ)) (q := q) (abs_le.mpr (by dsimp [n]; constructor <;> linarith)) b).1
    apply (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (show c-2*|b|+q*b ≤ c+(n:ℝ)*b by linarith))).trans
      ((hc n).trans (measure_mono (Ici_subset_Ici.mpr ?_)))
    exact (ENNReal.ofReal_le_ofReal nhi.le).trans_eq (by simp [n,ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one])
  · apply ge_of_tendsto (EReal.tendsto_coe.mpr (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio θ))))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hθ)] with t (ht : t < θ) (tp : 0 < t)
    have feas : Feasible (netLaw V U) 0 t := ⟨tp,integrable_exp_mul_of_nonneg_of_le (X := id) intNet tp.le ht.le,
      Cramer.strict_before mean intNet (by simp [zero]) tp ht⟩
    obtain ⟨c,hc⟩ := upper_count A feas
    let b := clockCGF U (-t)
    apply logScale_limsup (b := b) (c := c+2*|b|) tendsto_id
    filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
    let k := ⌊q⌋₊
    let n := k-1
    have kp : 1 ≤ k := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hq)
    have ns : n+1=k := Nat.sub_add_cancel kp
    have nr : (n:ℝ)+1=(k:ℝ) := by exact_mod_cast ns
    have nlo := Nat.floor_le (by linarith : 0 ≤ q)
    have nhi := Nat.lt_floor_add_one q
    have err := (rounding_error (n := (n:ℝ)) (q := q) (abs_le.mpr (by dsimp [k] at nr; constructor <;> linarith)) b).2
    apply (measure_mono (Ici_subset_Ici.mpr ?_)).trans ((hc n).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (show c+(n:ℝ)*b ≤ c+2*|b|+q*b by linarith))))
    rw [ns]; exact (show (k:ℝ≥0∞) = ENNReal.ofReal (k:ℝ) by simp).le.trans (ENNReal.ofReal_le_ofReal nlo)

end
end LeanQueueingTheory.Queue.GIGITail
