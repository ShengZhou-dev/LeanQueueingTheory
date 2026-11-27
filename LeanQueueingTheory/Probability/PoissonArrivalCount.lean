import LeanQueueingTheory.ContinuousTime.Epochs
import LeanQueueingTheory.Probability.ErlangDensity
import LeanQueueingTheory.Probability.Poisson
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-! # Fixed-time Poisson counts and the Bernoulli approximation (Definition 2.11) -/
namespace LeanQueueingTheory.Probability.Poisson
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal
open LeanQueueingTheory.ContinuousTime

/-- A finite binomial count cannot have a Poisson law of positive mean:
the latter has positive mass even above the binomial support. -/
theorem finite_binomial_ne_poisson (n : ℕ) (p : unitInterval) {a : ℝ≥0} (ha : 0 < a) :
    binomial n p ≠ poissonMeasure a := by
  intro h
  have eq := congrArg (fun μ : Measure ℕ => μ.real {n + 1}) h
  rw [binomial_real_singleton, poissonMeasure_real_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)] at eq
  simp only [Nat.cast_zero, zero_mul] at eq
  have hp : 0 < Real.exp (-(a : ℝ)) * (a : ℝ) ^ (n + 1) / (n + 1).factorial := by positivity
  exact hp.ne' eq.symm

/-- With one trial every Δ units, expected successes per unit time are the
success probability divided by Δ. Independence is unnecessary for this mean. -/
theorem trial_success_rate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (success : Fin n → Set Ω) (hs : ∀ i, MeasurableSet (success i))
    {p Δ : ℝ} (law : ∀ i, P.real (success i) = p) (hΔ : 0 < Δ) :
    (∫ ω, ∑ i, (success i).indicator (fun _ => (1 : ℝ)) ω ∂P) / (n*Δ) = p/Δ := by
  rw [integral_finsetSum _ (fun i _ => (integrable_const (1 : ℝ)).indicator (hs i))]
  simp only [integral_indicator (hs _), setIntegral_const, smul_eq_mul, mul_one, law,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', hΔ.ne']

/-- With unit trial spacing and a fair trial, either convention for p gives
one half success per unit time, whereas the printed reciprocal gives two. -/
theorem trial_reciprocal_counterexample : (1/2 : ℝ)/1 ≠ 1/(1-1/2) := by norm_num

/-- In the rare-event regime, each binomial count probability converges to
the textbook Poisson probability with parameter rate times duration. -/
theorem binomial_limit (rate duration : ℝ≥0) {p : ℕ → unitInterval}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 ((rate * duration : ℝ≥0) : ℝ)))
    (k : ℕ) : Tendsto (fun n => (binomial n (p n)) {k}) atTop (𝓝 (countLaw rate duration {k})) := by
  simp_rw [binomial_singleton, countLaw, poissonMeasure_singleton]
  exact ENNReal.tendsto_ofReal (tendsto_choose_mul_pow_of_tendsto_mul_atTop k h)

theorem countLaw_Iic (r t : ℝ≥0) (j : ℕ) :
    (countLaw r t).real (Iic j) = Erlang.tail j ((r : ℝ) * t) := by
  have hs : (↑(Finset.range (j + 1)) : Set ℕ) = Iic j := by ext k; simp
  rw [← hs, ← sum_measureReal_singleton]
  simp_rw [countLaw_singleton, mul_div_assoc]
  rw [← Finset.mul_sum, mul_comm]
  rfl

/-- If the epochs of an arrival stream are partial sums of independent rate-r
exponentials, its count on (0,t] has Poisson distribution with mean r*t.
The first exponential is the time from the origin to the first arrival. -/
theorem count_of_exponential_gaps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : Ω → Epochs) (hm : ∀ j, Measurable (fun ω => (e ω).time j))
    (X : ℕ → Ω → ℝ) {r : ℝ≥0} (hr : 0 < r) (ind : iIndepFun X P)
    (gap : ∀ i, HasLaw (X i) (expMeasure r) P)
    (epoch : ∀ j, (fun ω => (e ω).time j) =ᵐ[P] fun ω => ∑ i ∈ Finset.range (j + 1), X i ω)
    (t : ℝ≥0) : HasLaw (fun ω => (e ω).count t) (countLaw r t) P := by
  have hc := Epochs.measurable_count hm (measurable_const (a := (t : ℝ)))
  refine ⟨hc.aemeasurable, Measure.ext_of_Iic _ _ fun j => ?_⟩
  have he := (Erlang.epoch_hasLaw X (NNReal.coe_pos.mpr hr) ind gap j).congr (epoch j)
  have hset : (fun ω => (e ω).count (t : ℝ)) ⁻¹' Iic j = {ω | (e ω).time j ≤ t}ᶜ := by
    ext ω
    exact ((e ω).count_le t j).trans (not_le.symm)
  have hj : MeasurableSet {ω | (e ω).time j ≤ t} := measurableSet_le (hm j) measurable_const
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := countLaw r t)]
  congr 1
  rw [map_measureReal_apply hc measurableSet_Iic, hset, measureReal_compl hj, probReal_univ,
    he.measureReal_eq (p := fun x => x ≤ t) measurableSet_Iic, countLaw_Iic]
  let := he.isProbabilityMeasure_iff.mp inferInstance
  change 1 - (gammaMeasure (j + 1 : ℕ) r).real (Iic (t : ℝ)) = _
  rw [← cdf_eq_real, Erlang.gamma_cdf j (NNReal.coe_pos.mpr hr), if_pos t.coe_nonneg]
  ring

/-- No arrival falls at a prescribed deterministic time. Including the right
endpoint of a fixed observation window therefore leaves its count unchanged a.s. -/
theorem no_epoch_at_fixed_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) {r : ℝ} (hr : 0 < r) (ind : iIndepFun X P)
    (gap : ∀ i, HasLaw (X i) (expMeasure r) P) (t : ℝ) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, (∑ i ∈ Finset.range (j + 1), X i ω) ≠ t := by
  apply ae_all_iff.mpr
  intro j
  apply ((Erlang.epoch_hasLaw X hr ind gap j).ae_iff (p := fun x => x ≠ t) (by fun_prop)).mpr
  rw [ae_iff]
  simp [gammaMeasure]

/-- On any space carrying a measurable iid exponential sequence, there exists
one locally finite stream for all horizons. Its epochs are the actual partial
sums almost surely, and its counts have the fixed-time Poisson laws. -/
theorem exists_stream_of_exponential_gaps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    {r : ℝ≥0} (hr : 0 < r) (ind : iIndepFun X P) (gap : ∀ i, HasLaw (X i) (expMeasure r) P) :
    ∃ e : Ω → Epochs, (∀ j, Measurable (fun ω => (e ω).time j)) ∧ (∀ ω, 0 < (e ω).time 0) ∧
      (∀ᵐ ω ∂P, ∀ j, (e ω).time j = ∑ i ∈ Finset.range (j + 1), X i ω) ∧
      ∀ t : ℝ≥0, HasLaw (fun ω => (e ω).count t) (countLaw r t) P := by
  classical
  have hr' : 0 < (r : ℝ) := hr
  let := isProbabilityMeasure_expMeasure hr'
  let S (ω : Ω) (n : ℕ) := ∑ i ∈ Finset.range (n + 1), X i ω
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 < X i ω := by
    apply ae_all_iff.mpr
    intro i
    apply ((gap i).ae_iff (p := fun x => 0 < x) (by fun_prop)).mpr
    rw [ae_iff]
    change expMeasure (r : ℝ) {x : ℝ | ¬0 < x} = 0
    simp only [not_lt]
    rw [← ofReal_measureReal]
    change ENNReal.ofReal ((expMeasure (r : ℝ)).real (Iic 0)) = 0
    rw [← cdf_eq_real, cdf_expMeasure_eq hr']
    norm_num
  have hint : Integrable (X 0) P := ((gap 0).identDistrib HasLaw.id).integrable_iff.mpr (by
    change Integrable (fun x : ℝ => x) (expMeasure (r : ℝ))
    simpa only [pow_one] using Exponential.integrable_power hr' 1)
  have hlln := strong_law_ae_real X hint (fun _ _ hij => ind.indepFun hij)
    (fun i => (gap i).identDistrib (gap 0))
  rw [(gap 0).integral_eq, Exponential.mean hr'] at hlln
  have good : ∀ᵐ ω ∂P, 0 < S ω 0 ∧ StrictMono (S ω) ∧ ∀ t, ∃ j, t < S ω j := by
    filter_upwards [hpos, hlln] with ω pos lim
    refine ⟨by simpa [S] using pos 0, ?_, ?_⟩
    · apply strictMono_nat_of_lt_succ
      intro n
      simpa [S, Finset.sum_range_succ _ (n + 1)] using pos (n + 1)
    · have lim' := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos (one_div_pos.mpr hr') lim
      have diverges : Tendsto (S ω) atTop atTop := by
        apply (lim'.comp (tendsto_add_atTop_nat 1)).congr'
        filter_upwards with n
        change ((n + 1 : ℕ) : ℝ) * (S ω n / ((n + 1 : ℕ) : ℝ)) = S ω n
        field_simp
      exact fun t => (diverges.eventually (eventually_gt_atTop t)).exists
  obtain ⟨bad, cover, mbad, null⟩ := exists_measurable_superset_of_null (ae_iff.mp good)
  have ok (ω : Ω) (h : ω ∉ bad) : 0 < S ω 0 ∧ StrictMono (S ω) ∧ ∀ t, ∃ j, t < S ω j := by
    by_contra hn
    exact h (cover hn)
  let e (ω : Ω) : Epochs := if h : ω ∈ bad then
    ⟨fun n => (n : ℝ) + 1, fun a b hij => add_lt_add_left (Nat.cast_lt.mpr hij : (a : ℝ) < b) 1,
      fun t => by obtain ⟨j, hj⟩ := exists_nat_gt t; exact ⟨j, by linarith⟩⟩
    else ⟨S ω, (ok ω h).2.1, (ok ω h).2.2⟩
  have me (j : ℕ) : Measurable (fun ω => (e ω).time j) := by
    have proj : (fun ω => (e ω).time j) = bad.piecewise (fun _ => (j : ℝ) + 1) (fun ω => S ω j) := by
      funext ω
      by_cases hb : ω ∈ bad <;> simp [e, hb, piecewise]
    rw [proj]
    exact measurable_const.piecewise mbad (Finset.measurable_fun_sum _ (fun i _ => hm i))
  have agree : ∀ᵐ ω ∂P, ∀ j, (e ω).time j = S ω j := by
    have hb : ∀ᵐ ω ∂P, ω ∉ bad := by simpa only [ae_iff, not_not, ofPred_mem_eq] using null
    filter_upwards [hb] with ω h
    simp [e, h]
  have first (ω : Ω) : 0 < (e ω).time 0 := by
    by_cases h : ω ∈ bad
    · simp [e, h]
    · simpa [e, h] using (ok ω h).1
  exact ⟨e, me, first, agree, count_of_exponential_gaps e me X hr ind gap (ae_all_iff.mp agree)⟩

/-- Fixed-time Poisson counts on the canonical exponential product space. -/
theorem canonical_count_stream (r : ℝ≥0) (hr : 0 < r) :
    let P := Measure.infinitePi (fun _ : ℕ => expMeasure (r : ℝ))
    ∃ e : (ℕ → ℝ) → Epochs, (∀ j, Measurable (fun ω => (e ω).time j)) ∧ (∀ ω, 0 < (e ω).time 0) ∧
      (∀ᵐ ω ∂P, ∀ j, (e ω).time j = ∑ i ∈ Finset.range (j + 1), ω i) ∧
      ∀ t : ℝ≥0, HasLaw (fun ω => (e ω).count t) (countLaw r t) P := by
  let : IsProbabilityMeasure (expMeasure (r : ℝ)) := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  let μ := fun _ : ℕ => expMeasure (r : ℝ)
  exact exists_stream_of_exponential_gaps (P := Measure.infinitePi μ) (fun i ω => ω i)
    (fun i => measurable_pi_apply i) hr (iIndepFun_infinitePi (X := fun _ => id) (P := μ) (fun _ => measurable_id))
    (fun i => (measurePreserving_eval_infinitePi μ i).hasLaw)

end LeanQueueingTheory.Probability.Poisson
