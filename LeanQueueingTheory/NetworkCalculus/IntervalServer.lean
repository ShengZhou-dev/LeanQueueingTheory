import LeanQueueingTheory.NetworkCalculus.IntervalTraffic

/-! # Failure of the t.a.c.-only residual service bound -/
namespace LeanQueueingTheory.NetworkCalculus.IntervalTraffic
open MeasureTheory Set
open scoped NNReal ENNReal

def start (w : Bool) : ℝ≥0 := if w then 3 else 1
noncomputable def tagged (w : Bool) : Curve := fun t =>
  ENNReal.ofReal (2*max 0 ((t:ℝ)-start w))
noncomputable def served (w : Bool) : Curve := fun t =>
  ENNReal.ofReal (traffic (!w) t - traffic (!w) (min (t:ℝ) (start w)))

theorem causal (w : Bool) : served w ≤ tagged w := by
  intro t
  apply ENNReal.ofReal_le_ofReal
  have h := (increment (!w) (min_le_left (t:ℝ) (start w))).2
  by_cases ht : (t:ℝ) ≤ start w
  · simp [min_eq_left ht,max_eq_left (sub_nonpos.mpr ht)]
  · simpa [min_eq_right (le_of_not_ge ht),max_eq_right (sub_nonneg.mpr (le_of_not_ge ht))] using h

theorem served_monotone (w : Bool) : Monotone (served w) := by
  intro s t h
  have st : (s:ℝ) ≤ t := h
  apply ENNReal.ofReal_le_ofReal
  by_cases hs : (s:ℝ) ≤ start w
  · rw [min_eq_left hs,sub_self]
    exact (increment _ (min_le_left ..)).1
  · have ht : (start w:ℝ) ≤ t := (le_of_not_ge hs).trans st
    rw [min_eq_right (le_of_not_ge hs),min_eq_right ht]
    linarith [(increment (!w) st).1]

theorem aggregate_curve (w : Bool) : Service (fun t => tagged w t+cross w t)
    (fun t => served w t+cross w t) capacity := by
  refine ⟨fun s t h => ENNReal.ofReal_le_ofReal (by change 2*(s:ℝ) ≤ 2*(t:ℝ); gcongr),
    by simp [capacity],fun t => ?_⟩
  by_cases h : t ≤ start w
  · have e := conv_le (fun s => tagged w s+cross w s) capacity t 0
    have h' : (t:ℝ) ≤ start w := h
    simpa [capacity,tagged,served,min_eq_left h',max_eq_left (sub_nonpos.mpr h')] using e
  · let a := start w
    have ha : a ≤ t := le_of_not_ge h
    have he : a+(t-a) = t := add_tsub_cancel_of_le ha
    have hh := conv_le (fun s => tagged w s+cross w s) capacity a (t-a)
    rw [he] at hh
    refine hh.trans ?_
    have h' : (a:ℝ) ≤ t := ha
    have hn := (increment (!w) h').1
    change tagged w a+cross w a+capacity (t-a) ≤ served w t+cross w t
    simp only [tagged,show start w = a from rfl,sub_self,max_self,mul_zero,ENNReal.ofReal_zero,zero_add,
      cross,capacity,NNReal.coe_sub ha,served,min_eq_right h']
    rw [←ENNReal.ofReal_add (nonneg w a.coe_nonneg) (mul_nonneg (by norm_num) (sub_nonneg.mpr h')),
      ←ENNReal.ofReal_add hn (nonneg w t.coe_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [complement w (t:ℝ),complement w (a:ℝ)]

/-- The aggregate satisfies even the supremum-over-time stochastic service
guarantee with zero error. Cross departures equal cross arrivals. -/
theorem aggregate_path : PathService coin (fun w t => tagged w t+cross w t)
    (fun w t => served w t+cross w t) capacity (fun _ => 0) := by
  intro t x
  have z (w : Bool) : serviceDebt (fun t => tagged w t+cross w t)
      (fun t => served w t+cross w t) capacity t ≤ 0 :=
    debt_le.mpr fun s _ => by simpa only [zero_add] using (aggregate_curve w).2.2 s
  have he : {w | (x:ℝ≥0∞) < serviceDebt (fun t => tagged w t+cross w t)
      (fun t => served w t+cross w t) capacity t} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun w => not_lt_of_ge ((z w).trans zero_le)
  change coin _ ≤ 0
  rw [he,measure_empty]

theorem residual_rate (v : ℝ≥0) : capacity v - unitRate v = unitRate v := by
  rw [capacity,unitRate,two_mul,ENNReal.ofReal_add v.coe_nonneg v.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.add_sub_cancel_right ENNReal.coe_ne_top]

/-- The unit-rate min-plus requirement at the fixed time four is at
least four minus the time at which the tagged flow starts. -/
theorem required (w : Bool) :
    ENNReal.ofReal (4-(start w:ℝ)) ≤ conv (tagged w) unitRate 4 := by
  apply le_conv
  intro u v e
  have eq : (u:ℝ)+v=4 := by exact_mod_cast e
  change _ ≤ ENNReal.ofReal (2*max 0 ((u:ℝ)-start w))+(v:ℝ≥0∞)
  rw [←ENNReal.ofReal_coe_nnreal (p := v),←ENNReal.ofReal_add (mul_nonneg (by norm_num) (le_max_left ..)) v.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  linarith only [eq,le_max_left (0:ℝ) ((u:ℝ)-start w),le_max_right (0:ℝ) ((u:ℝ)-start w)]

theorem tagged_debt (w : Bool) : served w 4 < conv (tagged w) unitRate 4 := by
  apply lt_of_lt_of_le _ (required w)
  cases w <;> norm_num [served,traffic,high,start,ENNReal.ofReal_lt_ofReal_iff]

theorem residual_fails :
    ¬WeakService coin tagged served (fun t => capacity t-unitRate t)
      (conv tailBound (fun _ => 0)) := by
  intro hs
  have h := hs 4 0
  simp only [residual_rate,ENNReal.coe_zero,pos_iff_ne_zero,ne_eq,tsub_eq_zero_iff_le,not_le] at h
  have univ : {w | served w 4 < conv (tagged w) unitRate 4} = univ :=
    eq_univ_iff_forall.mpr tagged_debt
  rw [univ,measure_univ] at h
  have e := conv_le tailBound (fun _ => 0) 0 0
  simp only [tailBound,show (0:ℝ≥0)<2 by norm_num,if_true,add_zero] at e
  exact (not_le_of_gt (by norm_num : ENNReal.ofReal (1/2) < 1)) (h.trans e)

end LeanQueueingTheory.NetworkCalculus.IntervalTraffic
