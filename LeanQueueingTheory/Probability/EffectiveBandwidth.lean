import Mathlib.Probability.Moments.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic

/-! # The log moment generating function, rate transform and effective bandwidth
The supremum is restricted to the actual exponential integrability domain.
This implements the extended-real convention of an infinite CGF off-domain.
-/
namespace LeanQueueingTheory.Probability.LargeDeviations
open ProbabilityTheory MeasureTheory Set Real
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def rate (X : Ω → ℝ) (P : Measure Ω) (x : ℝ) : EReal :=
  ⨆ θ : {θ : ℝ // Integrable (fun ω => exp (θ*X ω)) P}, ((θ.val*x - cgf X P θ.val : ℝ) : EReal)

omit [IsProbabilityMeasure P] in
theorem fenchel_bound {X : Ω → ℝ} {θ : ℝ} (h : Integrable (fun ω => exp (θ*X ω)) P) (x : ℝ) :
    ((θ*x - cgf X P θ : ℝ) : EReal) ≤ rate X P x :=
  iSup_le_iff.mp (le_refl (rate X P x)) ⟨θ,h⟩

theorem rate_nonneg (X : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (x : ℝ) :
    0 ≤ rate X P x := by
  have h : Integrable (fun ω => exp (0*X ω)) P := by simpa only [zero_mul,exp_zero] using integrable_const (μ := P) (1 : ℝ)
  simpa using fenchel_bound h x

noncomputable def bandwidth (X : Ω → ℝ) (P : Measure Ω) (θ : ℝ) := cgf X P θ / θ

theorem capacity_criterion (X : Ω → ℝ) (P : Measure Ω) {θ : ℝ} (hθ : 0 < θ) (C : ℝ) :
    bandwidth X P θ < C ↔ cgf X P θ < θ*C := by
  rw [bandwidth,div_lt_iff₀ hθ,mul_comm]

omit [IsProbabilityMeasure P] in
theorem bandwidth_additive {I : Type*} (X : I → Ω → ℝ) {θ : ℝ} (s : Finset I)
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hi : ∀ i ∈ s, Integrable (fun ω => exp (θ*X i ω)) P) :
    bandwidth (∑ i ∈ s, X i) P θ = ∑ i ∈ s, bandwidth (X i) P θ := by
  simp only [bandwidth,hind.cgf_sum hm hi,Finset.sum_div]

theorem bandwidth_constant (a : ℝ) (P : Measure Ω) [IsProbabilityMeasure P] {θ : ℝ} (hθ : θ ≠ 0) :
    bandwidth (fun _ => a) P θ = a := by simp [bandwidth,cgf,mgf,hθ]

/-- Chernoff bound for the actual total offered input over a finite collection
of independent slots. It yields the one-sided large-deviation upper estimate. -/
theorem finite_chernoff {I : Type*} (X : I → Ω → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (s : Finset I)
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hi : ∀ i ∈ s, Integrable (fun ω => exp (θ*X i ω)) P) (q : ℝ) :
    P.real {ω | q ≤ (∑ i ∈ s, X i) ω} ≤ exp (-θ*q + ∑ i ∈ s, cgf (X i) P θ) := by
  rw [←hind.cgf_sum hm hi]
  exact measure_ge_le_exp_cgf q hθ (hind.integrable_exp_mul_sum hm hi)

/-- With common log moment generating function, the overload estimate is an
exponentially decreasing function of both buffer threshold and interval length. -/
theorem overload {X : ℕ → Ω → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hi : ∀ i, Integrable (fun ω => exp (θ*X i ω)) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (q C : ℝ) (n : ℕ) :
    P.real {ω | q+C*n ≤ (∑ i ∈ Finset.range n, X i) ω} ≤
      exp (-θ*q) * exp (cgf (X 0) P θ - θ*C)^n := by
  have HE (i : ℕ) : cgf (X i) P θ = cgf (X 0) P θ :=
    congrArg log (mgf_congr_of_identDistrib _ _ (hd i) θ)
  have hh := finite_chernoff X hθ (Finset.range n) hm hind (fun i _ => hi i) (q+C*n)
  simp_rw [HE, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  rw [← Real.exp_nat_mul, ←Real.exp_add]
  exact hh.trans_eq (congrArg exp (by ring))

/-- A union over every possible excursion length of the stationary workload.
The geometric series is finite whenever effective bandwidth is below capacity. -/
theorem workload_tail {X : ℕ → Ω → ℝ} {θ C : ℝ} (hθ : 0 < θ)
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hi : ∀ i, Integrable (fun ω => exp (θ*X i ω)) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (hc : bandwidth (X 0) P θ < C) (q : ℝ) :
    P (⋃ n : ℕ, {ω | q+C*n ≤ (∑ i ∈ Finset.range n, X i) ω}) ≤
      ENNReal.ofReal (exp (-θ*q) * (1-exp (cgf (X 0) P θ-θ*C))⁻¹) := by
  let r := exp (cgf (X 0) P θ - θ*C)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr ((capacity_criterion _ _ hθ _).mp hc))
  have hsum := (hasSum_geometric_of_lt_one (exp_pos _).le hr).mul_left (exp (-θ*q))
  have hb (n : ℕ) : P {ω | q+C*n ≤ (∑ i ∈ Finset.range n, X i) ω} ≤
      ENNReal.ofReal (exp (-θ*q)*r^n) := by
    rw [←ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (overload hθ.le hm hind hi hd q C n)
  exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hb).trans_eq (by
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (exp_pos _).le (pow_nonneg (exp_pos _).le n)) hsum.summable, hsum.tsum_eq]))

end LeanQueueingTheory.Probability.LargeDeviations
