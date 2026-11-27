import LeanQueueingTheory.Probability.Cramer
import LeanQueueingTheory.Probability.AdjustmentCoefficient

/-! # Queue overflow from block log moments and open-set lower bounds

The input blocks may be dependent. The two bounds use different hypotheses:
geometric summability of tilted block moments, and a local probability lower
estimate for a *single* long block.
-/
namespace LeanQueueingTheory.Probability.LargeDeviations
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
def overflowProb (P : Measure Ω) (A : ℕ → Ω → ℝ) (C q : ℝ) :=
  P (⋃ n, {ω | q ≤ A n ω - (n:ℝ)*C})

/-- Lemma 8.1 for a single admissible tilt, with a limiting block cumulant.
Only the long blocks need satisfy a common geometric bound. -/
theorem overflow_upper_scgf {A : ℕ → Ω → ℝ} {C t Λ : ℝ} (ht : 0 < t)
    (hi : ∀ n, Integrable (fun ω => exp (t*A n ω)) P)
    (scgf : Tendsto (fun n : ℕ => cgf (A n) P t/n) atTop (𝓝 Λ)) (gap : Λ < t*C) :
    limsup (fun q : ℝ => logScale (overflowProb P A C q) q) atTop ≤ ((-t:ℝ):EReal) := by
  obtain ⟨d,hd,hd'⟩ := exists_between gap
  let w := fun n : ℕ => exp (cgf (A n) P t - (n:ℝ)*(t*C))
  have summ : Summable w := by
    apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (sub_neg.mpr hd')))
    filter_upwards [scgf.eventually_lt_const hd,eventually_gt_atTop 0] with n hn hp
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have eq := (div_lt_iff₀ (by exact_mod_cast hp : 0 < (n:ℝ))).mp hn
    linarith
  let D := ∑' n, w n
  have nonneg : 0 ≤ D := tsum_nonneg (fun _ => (exp_pos _).le)
  apply logScale_limsup (c := log (D+1)) tendsto_id
  apply Eventually.of_forall
  intro q
  have bound (n : ℕ) : P {ω | q ≤ A n ω - (n:ℝ)*C} ≤ ENNReal.ofReal (exp (-t*q)*w n) := by
    rw [←ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have he := measure_ge_le_exp_cgf (q+(n:ℝ)*C) ht.le (hi n)
    simp_rw [le_sub_iff_add_le]
    apply he.trans_eq
    dsimp [w]; rw [←Real.exp_add]; congr 1; ring
  apply (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum bound).trans ?_)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (exp_pos _).le (exp_pos _).le) (summ.mul_left _),
    tsum_mul_left,Real.exp_add,Real.exp_log (by linarith : 0 < D+1)]
  apply ENNReal.ofReal_le_ofReal
  change exp (-t*q)*D ≤ _
  rw [id_eq,show q*(-t) = -t*q by ring]; nlinarith [exp_pos (-t*q)]

/-- Local open-set lower estimates for the offered load over one block. -/
def BlockLower (P : Measure Ω) (A : ℕ → Ω → ℝ) (I : ℝ → EReal) : Prop :=
  ∀ U : Set ℝ, IsOpen U → ∀ y ∈ U, -I y ≤ liminf
    (fun n : ℕ => logScale (P {ω | A n ω / n ∈ U}) n) atTop

omit [IsProbabilityMeasure P] in
private theorem lower_duration {A : ℕ → Ω → ℝ} {I : ℝ → EReal} (lower : BlockLower P A I)
    {C y a b : ℝ} (ha : 0 < a) (hy : C+1/a < y) (hb : (b:EReal) < -I y) (bn : b ≤ 0) :
    ((a*b:ℝ):EReal) ≤ liminf (fun q : ℝ => logScale (overflowProb P A C q) q) atTop := by
  let N := fun q : ℝ => ⌈a*q⌉₊
  have grows : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_const_mul_atTop_of_pos ha |>.mpr tendsto_id)
  have h := eventually_lt_of_lt_liminf (hb.trans_le (lower _ isOpen_Ioi y hy))
  apply logScale_liminf (c := b) tendsto_id
  filter_upwards [grows.eventually h,eventually_gt_atTop (0:ℝ)] with q hq qp
  have np : 0 < N q := Nat.ceil_pos.mpr (mul_pos ha qp)
  have np' : 0 < (N q:ℝ) := by exact_mod_cast np
  have up : (N q:ℝ) ≤ a*q+1 := (Nat.ceil_lt_add_one (mul_nonneg ha.le qp.le)).le
  apply le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (show b+q*(a*b) ≤ (N q:ℝ)*b by nlinarith [mul_le_mul_of_nonpos_right up bn]))) ?_
  apply (exp_le_of_le_logScale np' hq.le).trans (measure_mono ?_)
  intro ω hω
  refine mem_iUnion.mpr ⟨N q,?_⟩
  change C+1/a < A (N q) ω/(N q:ℝ) at hω
  have excess := (lt_div_iff₀ np').mp hω
  have enough : q ≤ (N q:ℝ)/a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using Nat.le_ceil (a*q))
  change q ≤ A (N q) ω-(N q:ℝ)*C
  rw [add_mul,one_div_mul_eq_div] at excess
  linarith

omit [IsProbabilityMeasure P] in
/-- Lemma 8.2. The open half-line in the block lower bound may end at an
atom or at the boundary of the rate domain. A slightly longer excursion
puts the target in the interior. -/
theorem overflow_lower {A : ℕ → Ω → ℝ} {I : ℝ → EReal} (lower : BlockLower P A I)
    (nonneg : ∀ y, 0 ≤ I y) (C : ℝ) :
    -(⨅ a : {v : ℝ // 0 < v}, (a.val:EReal)*I (C+1/a.val)) ≤
      liminf (fun q : ℝ => logScale (overflowProb P A C q) q) atTop := by
  rw [EReal.neg_le]; apply le_iInf; intro a; rw [EReal.neg_le]
  let y := C+1/a.val
  change -((a.val:EReal)*I y) ≤ _
  cases e : I y using EReal.rec with
  | bot => simpa [e] using nonneg y
  | top => simp [EReal.coe_mul_top_of_pos a.property]
  | coe r =>
    have rp : 0 ≤ r := EReal.coe_nonneg.mp (e ▸ nonneg y)
    rw [←EReal.coe_mul,←EReal.coe_neg,show -(a.val*r)=a.val*(-r) by ring]
    apply le_of_tendsto (EReal.tendsto_coe.mpr ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi a.val) tendsto_id).mul_const (-r)))
    filter_upwards [self_mem_nhdsWithin] with u (hu : a.val < u)
    apply le_of_tendsto (EReal.tendsto_coe.mpr ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (-r)) tendsto_id).const_mul u))
    filter_upwards [self_mem_nhdsWithin] with b (hb : b < -r)
    change ((u*b:ℝ):EReal) ≤ _
    apply lower_duration lower (a.property.trans hu) (y := y) (by
      dsimp [y]; linarith [one_div_lt_one_div_of_lt a.property hu]) _ (by linarith)
    simpa only [e,←EReal.coe_neg,EReal.coe_lt_coe_iff] using hb

end
end LeanQueueingTheory.Probability.LargeDeviations
