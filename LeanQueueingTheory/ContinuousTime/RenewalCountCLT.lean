import LeanQueueingTheory.ContinuousTime.RenewalShortWindow
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-! # Inverting the central limit theorem at a deterministic renewal horizon -/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology NNReal ENNReal

private noncomputable def crossing (d s : ℝ) := ⌊s^2+d*s⌋₊+1

private theorem quadratic_top (d : ℝ) : Tendsto (fun s : ℝ => s^2+d*s) atTop atTop := by
  have h : Tendsto (fun s : ℝ => s+d) atTop atTop := tendsto_atTop_add_const_right atTop d tendsto_id
  simpa only [id_eq,add_mul,← sq] using h.atTop_mul_atTop₀ (tendsto_id (α := ℝ))

private theorem crossing_top (d : ℝ) : Tendsto (crossing d) atTop atTop :=
  (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp (quadratic_top d))

private theorem crossing_offset (d : ℝ) :
    Tendsto (fun s : ℝ => ((crossing d s : ℝ)-s^2)/s) atTop (𝓝 d) := by
  have inv : Tendsto (fun s : ℝ => 1/s) atTop (𝓝 0) := by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ => d) (h := fun s : ℝ => d+1/s)
    tendsto_const_nhds (by simpa using tendsto_const_nhds.add inv)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [le_div_iff₀ hs]
    have h := Nat.lt_floor_add_one (s^2+d*s)
    simp only [crossing,Nat.cast_add,Nat.cast_one]
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℝ),(quadratic_top d).eventually_ge_atTop 0] with s hs hy
    rw [div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
    have h := Nat.floor_le hy
    simp only [crossing,Nat.cast_add,Nat.cast_one]
    linarith

private theorem crossing_scale (d : ℝ) :
    Tendsto (fun s : ℝ => sqrt (crossing d s)/s) atTop (𝓝 1) := by
  have h := (crossing_offset d).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ratio : Tendsto (fun s : ℝ => (crossing d s : ℝ)/s^2) atTop (𝓝 1) := by
    have e : Tendsto (fun s : ℝ => 1+(((crossing d s : ℝ)-s^2)/s)*s⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add h
    apply e.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    field_simp
    ring
  have lim := ratio.sqrt
  rw [Real.sqrt_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq hs.le]

private theorem crossing_shift (m d : ℝ) :
    Tendsto (fun s : ℝ => m*((crossing d s : ℝ)-s^2)/sqrt (crossing d s)) atTop (𝓝 (m*d)) := by
  have h := ((crossing_offset d).const_mul m).div (crossing_scale d) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have pos : 0 < sqrt (crossing d s) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
  change m*(((crossing d s : ℝ)-s^2)/s)/(sqrt (crossing d s)/s) = _
  field_simp

private theorem deterministic_inMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {a : ℝ → ℝ} {b : ℝ} (h : Tendsto a atTop (𝓝 b)) :
    TendstoInMeasure P (fun s _ => a s) atTop (fun _ => b) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with s hs
  simp [not_le.mpr hs]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} (S : DelayedStream P μ μ)

private theorem inverse_clt {m : ℝ} (mean : (∫ ω, S.gap 0 ω ∂P) = m)
    (second : MemLp (S.gap 0) 2 P) (d : ℝ)
    (atom : gaussianReal 0 (variance (S.gap 0) P).toNNReal {-(m*d)} = 0) :
    Tendsto (fun s : ℝ => P {ω | ((S.epochs ω).count (m*s^2) : ℝ) ≤ s^2+d*s})
      atTop (𝓝 (gaussianReal 0 (variance (S.gap 0) P).toNNReal (Ioi (-(m*d))))) := by
  let G := gaussianReal 0 (variance (S.gap 0) P).toNNReal
  let Z := fun (n : ℕ) ω => (sqrt n)⁻¹ * ((∑ j ∈ Finset.range n, S.gap j ω)-(n:ℝ)*m)
  have common (j : ℕ) : HasLaw (S.gap j) μ P := by cases j with
    | zero => exact S.first
    | succ j => exact S.later j
  have ident (j : ℕ) : IdentDistrib (S.gap j) (S.gap 0) P P :=
    ⟨(common j).aemeasurable,S.first.aemeasurable,(common j).map_eq.trans S.first.map_eq.symm⟩
  have raw := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := id) HasLaw.id second S.independent ident
  rw [mean] at raw
  have subseq : TendstoInDistribution (fun s => Z (crossing d s)) atTop id (fun _ => P) G := by
    exact ⟨fun s => raw.forall_aemeasurable _,measurable_id.aemeasurable,raw.tendsto.comp (crossing_top d)⟩
  let shift := fun s : ℝ => m*((crossing d s : ℝ)-s^2)/sqrt (crossing d s)
  have shifted := subseq.add_of_tendstoInMeasure_const (deterministic_inMeasure P (crossing_shift m d))
    (fun _ => aemeasurable_const)
  let Y := fun s ω => Z (crossing d s) ω + shift s
  let T := fun z : ℝ => z+m*d
  have law : TendstoInDistribution Y atTop T (fun _ => P) G := shifted
  have boundary : G.map T (frontier (Ioi 0)) = 0 := by
    rw [frontier_Ioi,Measure.map_apply (show Measurable T by dsimp [T]; fun_prop) (measurableSet_singleton _)]
    have eq : T ⁻¹' {0} = {-(m*d)} := by ext z; change z+m*d=0 ↔ z=-(m*d); constructor <;> intro h <;> linarith
    rw [eq]; exact atom
  have weak := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' law.tendsto (E := Ioi 0) boundary
  change Tendsto (fun s => (P.map (Y s)) (Ioi 0)) atTop (𝓝 (G.map T (Ioi 0))) at weak
  have limiting : G.map T (Ioi 0) = G (Ioi (-(m*d))) := by
    rw [Measure.map_apply (show Measurable T by dsimp [T]; fun_prop) measurableSet_Ioi]
    congr 1
    ext z; change 0 < z+m*d ↔ -(m*d) < z; constructor <;> intro h <;> linarith
  rw [limiting] at weak
  apply weak.congr'
  filter_upwards [(quadratic_top d).eventually_ge_atTop 0] with s hs
  rw [Measure.map_apply_of_aemeasurable (law.forall_aemeasurable s) measurableSet_Ioi]
  apply measure_congr
  let j := ⌊s^2+d*s⌋₊
  filter_upwards [S.cumulative j] with ω he
  apply propext
  change (0 < Z (crossing d s) ω + shift s) ↔ ((S.epochs ω).count (m*s^2) : ℝ) ≤ s^2+d*s
  rw [← Nat.le_floor_iff hs,(S.epochs ω).count_le]
  change _ ↔ m*s^2 < (S.epochs ω).time j
  rw [he]
  have hk : 0 < sqrt (crossing d s) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
  change (0 < (sqrt (crossing d s))⁻¹ * ((∑ i ∈ Finset.range (j+1), S.gap i ω)-(crossing d s : ℝ)*m) +
    m*((crossing d s : ℝ)-s^2)/sqrt (crossing d s)) ↔ _
  rw [← div_eq_inv_mul,← add_div,div_pos_iff_of_pos_right hk]
  constructor <;> intro h <;> linarith

/-- The count in real time, centered at t/m and scaled by sqrt(t/m)/m,
has the reflected normal limit. The single-point condition includes the
continuity points of a zero-variance limit. -/
theorem renewal_count_clt {m : ℝ} (hm : 0 < m) (mean : (∫ ω, S.gap 0 ω ∂P) = m)
    (second : MemLp (S.gap 0) 2 P) (x : ℝ)
    (atom : gaussianReal 0 (variance (S.gap 0) P).toNNReal {-x} = 0) :
    Tendsto (fun t : ℝ => P {ω | m * (((S.epochs ω).count t : ℝ)-t/m) / sqrt (t/m) ≤ x})
      atTop (𝓝 (gaussianReal 0 (variance (S.gap 0) P).toNNReal (Ioi (-x)))) := by
  have cancel : m*(x/m)=x := by field_simp
  have H := inverse_clt S mean second (x/m) (by rwa [cancel])
  rw [cancel] at H
  have scale : Tendsto (fun t : ℝ => sqrt (t/m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hm)
  apply (H.comp scale).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [Real.sq_sqrt (div_pos ht hm).le,show m*(t/m)=t by field_simp]
  congr 1
  ext ω
  change ((S.epochs ω).count t : ℝ) ≤ t/m + x/m * sqrt (t/m) ↔ m * (((S.epochs ω).count t : ℝ)-t/m)/sqrt (t/m) ≤ x
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (div_pos ht hm))]
  constructor <;> intro h
  · have d := mul_le_mul_of_nonneg_left h hm.le
    rw [mul_add,← mul_assoc m (x/m),cancel] at d
    linarith
  · apply (le_of_mul_le_mul_left (a := m) _ hm)
    rw [mul_add,← mul_assoc m (x/m),cancel]
    linarith

/-- The usual Gaussian CDF statement. For positive gap variance the
continuity condition holds at every real threshold. -/
theorem renewal_count_gaussian_cdf {m : ℝ} (hm : 0 < m) (mean : (∫ ω, S.gap 0 ω ∂P) = m)
    (second : MemLp (S.gap 0) 2 P) (x : ℝ)
    (atom : gaussianReal 0 (variance (S.gap 0) P).toNNReal {-x} = 0) :
    Tendsto (fun t : ℝ => P.real {ω | m * (((S.epochs ω).count t : ℝ)-t/m) / sqrt (t/m) ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 (variance (S.gap 0) P).toNNReal) x)) := by
  let G := gaussianReal 0 (variance (S.gap 0) P).toNNReal
  have symm : G.map (fun z => -z) = G := by simp [G,gaussianReal_map_neg]
  have tail : G (Ioi (-x)) = G (Iic x) := by
    calc
      _ = G (Ici (-x)) := measure_congr (Ioi_ae_eq_Ici' atom)
      _ = G.map (fun z => -z) (Iic x) := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Iic]; congr 1
        ext z; change -x ≤ z ↔ -z ≤ x; constructor <;> intro h <;> linarith
      _ = _ := by rw [symm]
  have limit := renewal_count_clt S hm mean second x atom
  change Tendsto _ _ (𝓝 (G (Ioi (-x)))) at limit
  rw [tail] at limit
  rw [cdf_eq_real]
  exact (ENNReal.tendsto_toReal (measure_ne_top G _)).comp limit

end LeanQueueingTheory.ContinuousTime.Renewal
