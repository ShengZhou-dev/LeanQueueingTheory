import LeanQueueingTheory.Probability.ExponentialMoments
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Rate conservation between successive GI/M/s arrivals (theorem 6.1)

At each positive level the pure-death path uses a fresh exponential clock.
Condition on the arriving population, next interarrival and clocks at higher
levels. These determine the remaining time in the cycle when this level is
first reached. If the level is never reached, that remaining time is zero.
-/
namespace LeanQueueingTheory.Queue.RenewalService
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

/-- The expected occupation before censoring a fresh rate-g clock at u. -/
noncomputable def occupation (g u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, (expMeasure g).real (Ioi t)

theorem occupation_eq {g u : ℝ} (hg : 0 < g) (hu : 0 ≤ u) :
    g * occupation g u = 1 - (expMeasure g).real (Ioi u) := by
  rw [occupation, ←intervalIntegral.integral_const_mul, Probability.Exponential.survival hg hu]
  have der (x : ℝ) : HasDerivAt (fun t : ℝ => -exp (-(g*t))) (g*exp (-(g*x))) x := by
    convert! ((((hasDerivAt_id x).const_mul g).neg.exp).neg) using 1; simp [mul_comm]
  calc
    _ = ∫ t in (0 : ℝ)..u, g * exp (-(g*t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hu] at ht
      exact congrArg (g * ·) (Probability.Exponential.survival hg ht.1)
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
        ((by fun_prop : Continuous (fun t => g*exp (-(g*t)))).intervalIntegrable _ _)]
      simp [sub_eq_add_neg,add_comm]

/-- The occupation integral is the expectation of the actual time spent at
the level, the lesser of the service clock and the remaining interarrival. -/
theorem occupation_min {g u : ℝ} (hg : 0 < g) (hu : 0 ≤ u) :
    (∫ x, min u (max 0 x) ∂expMeasure g) = occupation g u := by
  let := isProbabilityMeasure_expMeasure hg
  have hi : Integrable (fun x : ℝ => min u (max 0 x)) (expMeasure g) := by
    apply Integrable.of_bound (by fun_prop) u
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hu (le_max_left _ _))]
      exact min_le_left _ _
  rw [hi.integral_eq_integral_meas_lt (ae_of_all _ fun _ => le_min hu (le_max_left _ _)),
    occupation,intervalIntegral.integral_of_le hu,integral_Ioc_eq_integral_Ioo]
  have eqOn : ∀ t ∈ Ioi (0 : ℝ), (expMeasure g).real {a : ℝ | t < min u (max 0 a)} =
      (Iio u).indicator (fun t => (expMeasure g).real (Ioi t)) t := by
    intro t ht
    by_cases h : t < u
    · rw [indicator_of_mem (show t ∈ Iio u from h)]
      congr 1
      ext x
      simp [h,not_lt.mpr (show 0 ≤ t from (show 0 < t from ht).le)]
    · rw [indicator_of_notMem (show t ∉ Iio u from h)]
      simp [h]
  rw [setIntegral_congr_fun measurableSet_Ioi eqOn,
    integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  congr 2
  ext t
  simp [and_comm]

/-- Compare the tail of the population at consecutive pre-arrival epochs.
The retained post-arrival tail consists of every post-arrival state at or
above the cut, less paths that have finished the clock before the next arrival.
The same formula covers a finite capacity when the tested level is admissible. -/
theorem rate_conservation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (remaining : Ω → ℝ) (hX : Measurable X) (hr : Measurable remaining)
    (hr0 : ∀ ω, 0 ≤ remaining ω) (k s : ℕ) (hs : 0 < s) {μ : ℝ} (hμ : 0 < μ)
    (meanGap : ℝ) (_hgap : 0 < meanGap)
    (stationary : let g := (min (k+1) s : ℕ) * μ
      P.real (X ⁻¹' Ioi k) =
        ∫ ω, if k ≤ X ω then (expMeasure g).real (Ioi (remaining ω)) else 0 ∂P) :
    let g := (min (k+1) s : ℕ) * μ
    let timeMass := (∫ ω, if k ≤ X ω then occupation g (remaining ω) else 0 ∂P) / meanGap
    g * timeMass = meanGap⁻¹ * P.real (X ⁻¹' {k}) := by
  let g : ℝ := (min (k+1) s : ℕ) * μ
  have hg : 0 < g := mul_pos (by exact_mod_cast (show 0 < min (k+1) s by omega)) hμ
  let B := X ⁻¹' Ici k
  have hB : MeasurableSet B := hX measurableSet_Ici
  let surv := fun ω => (expMeasure g).real (Ioi (remaining ω))
  have hi : Integrable surv P := by
    have he : surv = fun ω => exp (-(g*remaining ω)) := funext fun ω =>
      Probability.Exponential.survival hg (hr0 ω)
    rw [he]
    apply Integrable.of_bound (by fun_prop) 1
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hg.le (hr0 ω)))
  have htail : P.real (X ⁻¹' Ioi k) = ∫ ω, B.indicator surv ω ∂P := by
    simpa only [B,surv,Set.indicator,mem_preimage,mem_Ici] using stationary
  have hpartition : P.real B = P.real (X ⁻¹' {k}) + P.real (X ⁻¹' Ioi k) := by
    have h : B = X ⁻¹' {k} ∪ X ⁻¹' Ioi k := by ext x; simp [B]; omega
    rw [h,measureReal_union (Disjoint.preimage X (by simp)) (hX measurableSet_Ioi)]
  have hfun : (fun ω => g * (if k ≤ X ω then occupation g (remaining ω) else 0)) =
      fun ω => B.indicator (fun _ => (1:ℝ)) ω - B.indicator surv ω := by
    funext ω
    by_cases h : k ≤ X ω
    · simp [B,h,Set.indicator,surv,occupation_eq hg (hr0 ω)]
    · simp [B,h,Set.indicator]
  change g * (_ / meanGap) = _
  have hiOne : ∫ ω, B.indicator (fun _ => (1:ℝ)) ω ∂P = P.real B := integral_indicator_one hB
  rw [←mul_div_assoc,←integral_const_mul,hfun,integral_sub ((integrable_const _).indicator hB)
    (hi.indicator hB),hiOne,←htail,hpartition]
  simp [div_eq_mul_inv,mul_comm]

/-- On the product of the other cycle data and the fresh exponential
clock, compute the transition tail by conditioning on the other data.
The next pre-arrival population is sampled after this clock rings or is
censored. Stationarity concerns its law only. -/
theorem cycle_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (Y : Ω × ℝ → ℕ) (remaining : Ω → ℝ) (k : ℕ) (g : ℝ) (hg : 0 < g)
    (hX : Measurable X) (hr : Measurable remaining)
    (same : IdentDistrib X Y P (P.prod (expMeasure g)))
    (cut : ∀ᵐ z ∂P.prod (expMeasure g), k < Y z ↔ k ≤ X z.1 ∧ remaining z.1 < z.2) :
    P.real (X ⁻¹' Ioi k) =
      ∫ ω, if k ≤ X ω then (expMeasure g).real (Ioi (remaining ω)) else 0 ∂P := by
  let := isProbabilityMeasure_expMeasure hg
  let E : Set (Ω × ℝ) := {z | k ≤ X z.1 ∧ remaining z.1 < z.2}
  have hm : MeasurableSet E := ((hX.comp measurable_fst) measurableSet_Ici).inter
    (measurableSet_lt (hr.comp measurable_fst) measurable_snd)
  let ind := E.indicator (fun _ => (1:ℝ))
  have hi : Integrable ind (P.prod (expMeasure g)) := (integrable_const _).indicator hm
  have he : P.real (X ⁻¹' Ioi k) = (P.prod (expMeasure g)).real E := by
    unfold Measure.real
    congr 1
    exact (same.measure_mem_eq measurableSet_Ioi).trans (measure_congr (cut.mono fun _ hz => propext hz))
  have hE : ∫ z, ind z ∂P.prod (expMeasure g) = (P.prod (expMeasure g)).real E := integral_indicator_one hm
  rw [he,←hE,integral_prod ind hi]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  dsimp only
  by_cases h : k ≤ X ω
  · rw [if_pos h]
    have e : (fun x => ind (ω,x)) = (Ioi (remaining ω)).indicator (fun _ => (1:ℝ)) := by
      funext x; simp [E,ind,h,Set.indicator]
    rw [e]
    exact integral_indicator_one measurableSet_Ioi
  · simp [E,ind,h]

end LeanQueueingTheory.Queue.RenewalService
