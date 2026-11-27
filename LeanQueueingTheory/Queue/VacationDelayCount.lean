import LeanQueueingTheory.Queue.VacationStarts

/-! # Busy-start population and the distribution of additional delay

The mixed Poisson count during the extra delay has the size-biased label
distribution of theorem 6.7. This identifies both the transform on its PGF
domain and the first moment without requiring a finite ordinary waiting time.
-/
namespace LeanQueueingTheory.Queue.VacationWorkload
open MeasureTheory ProbabilityTheory Set Real ContinuousTime StationaryWorkload VacationEmbedded
open LeanQueueingTheory.Probability.Randomization
open scoped NNReal ENNReal
variable (V : Measure ℝ≥0) [IsProbabilityMeasure V] (r u p : ℝ≥0)

noncomputable def vacationFraction := u * (mean V).toNNReal

omit [IsProbabilityMeasure V] in
theorem fraction_coe (hm : 0 < mean V) : (vacationFraction V u : ℝ) = (u:ℝ)*mean V := by
  simp [vacationFraction,Real.coe_toNNReal _ hm.le]

/-- The parameter range corresponds to real probability generating functions
on the interval [0,1]. The standby/residual transform itself exists for all
positive Laplace parameters. -/
theorem busy_delay_transform (hr : 0<r) (hv : Integrable (fun v : ℝ≥0 => (v:ℝ)) V)
    (hm : 0<mean V) (hd : 0<(p:ℝ)+(u:ℝ)*mean V) {t : ℝ} (ht : 0<t) (hle : t ≤ r) :
    Renewal.gapLST (extraDelay V p (vacationFraction V u)) t =
      (r:ℝ)*(1-G (busyStarts V r u p) (1-t/r))/(t*(∫ n : ℕ, (n:ℝ) ∂busyStarts V r u p)) := by
  have hr' : 0<(r:ℝ) := hr
  have h := busy_intensity V r u p hr hv hd
  have γ := ENNReal.toReal_pos h (measure_ne_top _ _)
  change 0 < (wakeCounts V r u p).real (Ioi 0) at γ
  have hh := busy_mean V r u p h hv
  have mb := pos_of_mul_pos_right (hh ▸ mul_pos hr' hd) γ.le
  have hz : 1-t/(r:ℝ) ∈ Icc 0 1 := ⟨sub_nonneg.mpr ((div_le_one hr').mpr hle),
    sub_le_self _ (div_nonneg ht.le hr'.le)⟩
  have hp := busy_pgf V r u p h hz
  have eq : (r:ℝ)*(1-(1-t/r)) = t := by field_simp; ring
  rw [eq] at hp
  rw [extra_transform V p _ hv hm ht,fraction_coe V u hm]
  apply (eq_div_iff (mul_pos ht mb).ne').mpr
  apply mul_left_cancel₀ γ.ne'
  calc
    _ = ((p:ℝ)/(p+u*mean V)+u*mean V/(p+u*mean V)*((1-lst V t)/(t*mean V))) *
          t * ((wakeCounts V r u p).real (Ioi 0) * (∫ n : ℕ, (n:ℝ) ∂busyStarts V r u p)) := by ring
    _ = (r:ℝ)*((wakeCounts V r u p).real (Ioi 0)*(1-G (busyStarts V r u p) (1-t/r))) := by
      rw [hh,hp]
      field_simp [hd.ne',ht.ne',hm.ne',hr'.ne']
      ring
    _ = _ := by ring

noncomputable def delayLaw := (extraDelay V p (vacationFraction V u)).map Real.toNNReal

theorem delay_count (hr : 0<r) (hv : Integrable (fun v : ℝ≥0 => (v:ℝ)) V)
    (hm : 0<mean V) (hd : 0<(p:ℝ)+(u:ℝ)*mean V) :
    arrivals r ∘ₘ delayLaw V u p = VacationBacklog.extra (busyStarts V r u p) := by
  have hr' : 0<(r:ℝ) := hr
  have h := busy_intensity V r u p hr hv hd
  have γ := ENNReal.toReal_pos h (measure_ne_top _ _)
  change 0 < (wakeCounts V r u p).real (Ioi 0) at γ
  have hh := busy_mean V r u p h hv
  have mb := pos_of_mul_pos_right (hh ▸ mul_pos hr' hd) γ.le
  have hi := busy_integrable V r u p h (integrable_service_count V r hv)
  let := busy_probability V r u p h
  let := VacationBacklog.probability _ hi mb
  have hpos : 0<p+vacationFraction V u := by
    exact_mod_cast (show 0 < (p:ℝ)+(vacationFraction V u:ℝ) by rwa [fraction_coe V u hm])
  let := extra_probability V p _ hpos hv hm
  let : IsProbabilityMeasure (delayLaw V u p) := Measure.isProbabilityMeasure_map (by fun_prop)
  apply Probability.pgf_ext
  intro z hz
  rcases hz.2.eq_or_lt with e | lt
  · rw [e]; simp
  have ht := mul_pos hr' (sub_pos.mpr lt)
  have hle : (r:ℝ)*(1-z) ≤ r := by nlinarith [mul_nonneg hr'.le hz.1]
  have e : 1-((r:ℝ)*(1-z))/r = z := by field_simp; ring
  have tr := busy_delay_transform V r u p hr hv hm hd ht hle
  rw [e] at tr
  rw [service_pgf _ r hz,delayLaw,integral_map (by fun_prop) (by fun_prop)]
  have he := VacationBacklog.pgf _ hi mb hz
  change (1-z)*((∫ k, z^k ∂VacationBacklog.extra (busyStarts V r u p))*_) =
    1-G (busyStarts V r u p) z at he
  calc
    _ = Renewal.gapLST (extraDelay V p (vacationFraction V u)) ((r:ℝ)*(1-z)) := by
      apply integral_congr_ae
      filter_upwards [extra_supported V p (vacationFraction V u)] with x hx
      simp [Real.coe_toNNReal _ hx,neg_mul]
    _ = _ := by rw [tr,←he]; field_simp [hr'.ne',(sub_pos.mpr lt).ne',mb.ne']

/-- A finite second moment of the busy-start count suffices to make the
increment integrable, even if the ordinary queue has infinite mean delay. -/
theorem delay_mean (hr : 0<r) (hv : Integrable (fun v : ℝ≥0 => (v:ℝ)) V)
    (hm : 0<mean V) (hd : 0<(p:ℝ)+(u:ℝ)*mean V)
    (h₂ : Integrable (fun n : ℕ => (n:ℝ)^2) (busyStarts V r u p)) :
    Integrable (fun v : ℝ≥0 => (v:ℝ)) (delayLaw V u p) ∧
    mean (delayLaw V u p) =
      ((∫ n : ℕ, (n:ℝ)^2 ∂busyStarts V r u p)-(∫ n : ℕ, (n:ℝ) ∂busyStarts V r u p))/
      (2*(r:ℝ)*(∫ n : ℕ, (n:ℝ) ∂busyStarts V r u p)) := by
  have hr' : 0<(r:ℝ) := hr
  have h := busy_intensity V r u p hr hv hd
  have γ := ENNReal.toReal_pos h (measure_ne_top _ _)
  change 0 < (wakeCounts V r u p).real (Ioi 0) at γ
  have hh := busy_mean V r u p h hv
  have mb := pos_of_mul_pos_right (hh ▸ mul_pos hr' hd) γ.le
  have hi := busy_integrable V r u p h (integrable_service_count V r hv)
  have he := VacationBacklog.mean_extra _ hi mb h₂
  rw [←delay_count V r u p hr hv hm hd] at he
  have hpos : 0<p+vacationFraction V u := by
    exact_mod_cast (show 0 < (p:ℝ)+(vacationFraction V u:ℝ) by rwa [fraction_coe V u hm])
  let := extra_probability V p _ hpos hv hm
  let : IsProbabilityMeasure (delayLaw V u p) := Measure.isProbabilityMeasure_map (by fun_prop)
  have hh' := ((Measure.integrable_comp_iff Measurable.of_discrete.aestronglyMeasurable).mp he.1).2
  simp only [Real.norm_natCast,arrivals,Kernel.coe_mk,Probability.Poisson.mean,NNReal.coe_mul] at hh'
  have hint : Integrable (fun v : ℝ≥0 => (v:ℝ)) (delayLaw V u p) := by
    simpa [←mul_assoc,hr'.ne'] using hh'.const_mul (r:ℝ)⁻¹
  refine ⟨hint,?_⟩
  have eq := he.2
  rw [service_count_mean _ r hint] at eq
  unfold mean
  field_simp [hr'.ne',mb.ne'] at eq ⊢
  linarith only [eq]

end LeanQueueingTheory.Queue.VacationWorkload
