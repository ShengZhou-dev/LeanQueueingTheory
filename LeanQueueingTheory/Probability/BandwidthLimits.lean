import LeanQueueingTheory.Probability.EffectiveBandwidth
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Effective bandwidth as the parameter and observation window vary -/
namespace LeanQueueingTheory.Probability.LargeDeviations
open ProbabilityTheory MeasureTheory Set Real Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The larger exponential moment alone suffices for monotonicity, including
the integrable endpoint of the moment-generating function's domain. -/
theorem bandwidth_mono {X : Ω → ℝ} {a b : ℝ} (ha : 0<a) (hab : a ≤ b)
    (hb : Integrable (fun ω => exp (b * X ω)) P) : bandwidth X P a ≤ bandwidth X P b := by
  have bpos := ha.trans_le hab
  have hi := integrable_exp_mul_of_nonneg_of_le hb ha.le hab
  let p := a/b
  have hp : 0 ≤ p := (div_pos ha bpos).le
  have hp' : p ≤ 1 := (div_le_one bpos).mpr hab
  have eq (ω : Ω) : exp (b*X ω) ^ p = exp (a*X ω) := by
    rw [←Real.exp_mul]
    congr 1
    dsimp [p]
    field_simp
  have he := (Real.concaveOn_rpow hp hp').le_map_integral (μ := P) (f := fun ω => exp (b*X ω))
    (Real.continuous_rpow_const hp).continuousOn isClosed_Ici
    (.of_forall fun ω => (exp_pos _).le) hb (by simpa [Function.comp_def,eq] using hi)
  simp only [eq] at he
  change mgf X P a ≤ (mgf X P b)^p at he
  have hl := Real.log_le_log (mgf_pos hi) he
  rw [Real.log_rpow (mgf_pos hb)] at hl
  rw [bandwidth,bandwidth,div_le_div_iff₀ ha bpos]
  change log (mgf X P a) * b ≤ log (mgf X P b) * a
  exact (mul_le_mul_of_nonneg_right hl bpos.le).trans_eq (by unfold p; field_simp)

theorem bandwidth_zero {X : Ω → ℝ} (h : 0 ∈ interior (integrableExpSet X P)) :
    Tendsto (bandwidth X P) (𝓝[≠] 0) (𝓝 (∫ ω, X ω ∂P)) := by
  have hd := (analyticAt_cgf h).differentiableAt.hasDerivAt.tendsto_slope
  have he : slope (cgf X P) 0 = bandwidth X P := by
    funext a
    simp [slope_def_field,bandwidth]
  simpa [he,deriv_cgf_zero h] using hd

/-- Long-horizon definition, allowing dependence between slots of a source.
X n is the accumulated traffic in the first n slots. -/
def HasEffectiveBandwidth (X : ℕ → Ω → ℝ) (P : Measure Ω) (θ α : ℝ) : Prop :=
  Tendsto (fun n : ℕ => bandwidth (X n) P θ / n) atTop (𝓝 α)

theorem long_bandwidth_mono {X : ℕ → Ω → ℝ} {a b α β : ℝ} (ha : 0<a) (hab : a≤b)
    (hb : ∀ n, Integrable (fun ω => exp (b*X n ω)) P)
    (hA : HasEffectiveBandwidth X P a α) (hB : HasEffectiveBandwidth X P b β) : α ≤ β :=
  le_of_tendsto_of_tendsto' hA hB (fun n => div_le_div_of_nonneg_right
    (bandwidth_mono ha hab (hb n)) (Nat.cast_nonneg _))

omit [IsProbabilityMeasure P] in
/-- Aggregating independent sources commutes with the long-horizon limit.
No within-source independence is required. -/
theorem long_bandwidth_sum {I : Type*} (s : Finset I) (X : I → ℕ → Ω → ℝ)
    (θ : ℝ) (α : I → ℝ) (hm : ∀ i n, Measurable (X i n))
    (hind : ∀ n, iIndepFun (fun i => X i n) P)
    (hi : ∀ n, ∀ i ∈ s, Integrable (fun ω => exp (θ*X i n ω)) P)
    (h : ∀ i ∈ s, HasEffectiveBandwidth (X i) P θ (α i)) :
    HasEffectiveBandwidth (fun n => ∑ i ∈ s, X i n) P θ (∑ i ∈ s, α i) := by
  unfold HasEffectiveBandwidth at *
  convert tendsto_finsetSum s h using 1
  funext n
  rw [bandwidth_additive _ s (fun i => hm i n) (hind n) (hi n),Finset.sum_div]

omit [IsProbabilityMeasure P] in
theorem iid_bandwidth {X : ℕ → Ω → ℝ} (θ : ℝ) (hm : ∀ n, Measurable (X n))
    (hind : iIndepFun X P) (hi : ∀ n, Integrable (fun ω => exp (θ*X n ω)) P)
    (hd : ∀ n, IdentDistrib (X n) (X 0) P P) :
    HasEffectiveBandwidth (fun n => ∑ j ∈ Finset.range n, X j) P θ (bandwidth (X 0) P θ) := by
  unfold HasEffectiveBandwidth
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [bandwidth_additive _ _ hm hind (fun i _ => hi i)]
  have he (i : ℕ) : bandwidth (X i) P θ = bandwidth (X 0) P θ := by
    simp only [bandwidth,cgf, mgf_congr_of_identDistrib _ _ (hd i)]
  simp [he,ne_of_gt hn]

end LeanQueueingTheory.Probability.LargeDeviations
