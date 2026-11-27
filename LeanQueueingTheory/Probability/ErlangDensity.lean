import LeanQueueingTheory.Probability.Erlang
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Densities of serial exponential stages and their distribution functions -/
namespace LeanQueueingTheory.Probability.Erlang
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory

noncomputable def kernel (n : ℕ) (r t : ℝ) : ℝ := r ^ (n + 1) / n.factorial * t ^ n * exp (-(r * t))

theorem integer_density (n : ℕ) (r t : ℝ) :
    gammaPDFReal (n + 1 : ℕ) r t = if 0 ≤ t then kernel n r t else 0 := by
  have hp : r ^ ((n + 1 : ℕ) : ℝ) = r ^ (n + 1) := Real.rpow_natCast _ _
  rw [gammaPDFReal, hp, Nat.cast_succ, Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]
  rfl

/-- One more independent exponential stage convolves an integer gamma
density with an exponential density. Both factors vanish off their support. -/
theorem convolve_stage (n : ℕ) {r : ℝ} (hr : 0 < r) :
    gammaMeasure (n + 1 : ℕ) r ∗ expMeasure r = gammaMeasure (n + 2 : ℕ) r := by
  unfold expMeasure gammaMeasure
  rw [conv_withDensity_eq_lconvolution (by unfold gammaPDF; fun_prop) (by unfold gammaPDF; fun_prop)]
  congr 1
  funext t
  rw [lconvolution_def]
  have prodEq : (fun x => gammaPDF (n + 1 : ℕ) r x * gammaPDF 1 r (-x + t)) =
      (Icc 0 t).indicator (fun x => ENNReal.ofReal (r ^ (n + 2) / n.factorial * exp (-(r * t)) * x ^ n)) := by
    funext x
    rw [gammaPDF, gammaPDF, integer_density, show (1 : ℝ) = ((0 + 1 : ℕ) : ℝ) by norm_num, integer_density]
    by_cases hx : 0 ≤ x
    · by_cases hxt : x ≤ t
      · rw [if_pos hx, if_pos (by linarith), indicator_of_mem (show x ∈ Icc 0 t from ⟨hx, hxt⟩), ← ENNReal.ofReal_mul]
        · congr 1
          simp only [kernel, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, pow_zero, mul_one]
          rw [show -(r * (-x + t)) = -(r * t) - (-(r * x)) by ring, Real.exp_sub]
          field_simp; ring
        · unfold kernel; positivity
      · simp [hx, show ¬0 ≤ -x + t by linarith, Set.indicator, hxt]
    · simp [hx, Set.indicator]
  rw [prodEq, lintegral_indicator measurableSet_Icc]
  rw [gammaPDF, integer_density]
  by_cases ht : 0 ≤ t
  · rw [if_pos ht, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
        integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, kernel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
    · exact (continuous_const.mul (continuous_id.pow n)).continuousOn.integrableOn_compact isCompact_Icc
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := t))] with x hx
      have := hx.1; positivity
  · simp [ht]

private noncomputable def sumLaw (r : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => gammaMeasure (n + 1 : ℕ) r

/-- Real independent exponentials on an arbitrary probability space. -/
private theorem sum_gamma {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) {r : ℝ} (hr : 0 < r) (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure r) P) (s : Finset ι) :
    HasLaw (fun ω => ∑ i ∈ s, X i ω) (sumLaw r s.card) P := by
  classical
  let := isProbabilityMeasure_expMeasure hr
  induction s using Finset.induction_on with
  | empty => constructor <;> simp [sumLaw]
  | @insert i s hi ih =>
    have hd := hind.indepFun_finsetSum_of_notMem₀ (fun j => (hlaw j).aemeasurable) hi
    have he : (∑ j ∈ s, X j) = fun ω => ∑ j ∈ s, X j ω := by ext ω; simp
    rw [he] at hd
    let := ih.isProbabilityMeasure_iff.mp inferInstance
    have h := hd.hasLaw_fun_add ih (hlaw i)
    have hc : sumLaw r s.card ∗ expMeasure r = sumLaw r (s.card + 1) := by
      cases s.card with
      | zero => simpa [sumLaw, expMeasure] using Measure.dirac_zero_conv (expMeasure r)
      | succ n => exact convolve_stage n hr
    rw [hc] at h
    simpa only [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm (X i _)] using h

/-- Distribution of the (n+1)-st arrival epoch with independent exponential gaps. -/
theorem epoch_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) {r : ℝ} (hr : 0 < r) (ind : iIndepFun X P)
    (gap : ∀ i, HasLaw (X i) (expMeasure r) P) (n : ℕ) :
    HasLaw (fun ω => ∑ i ∈ Finset.range (n + 1), X i ω) (gammaMeasure (n + 1 : ℕ) r) P := by
  simpa only [Finset.card_range, sumLaw] using sum_gamma X hr ind gap (Finset.range (n + 1))

/-- Identify the product-space sum with the Gamma measure at the common stage rate. -/
theorem homogeneous_density (n : ℕ) {baseRate : ℝ} (h : 0 < baseRate) :
    law (homogeneous (n + 1) baseRate (Nat.succ_pos _) h) =
      gammaMeasure (n + 1 : ℕ) ((n + 1 : ℕ) * baseRate) := by
  let p := homogeneous (n + 1) baseRate (Nat.succ_pos _) h
  let μ := fun i : Fin (n + 1) => expMeasure (p.rate i)
  have hh := sum_gamma (fun i (x : Fin (n + 1) → ℝ) => x i) (p.rate_pos 0)
    (iIndepFun_pi (μ := μ) (fun _ => aemeasurable_id))
    (fun i => (measurePreserving_eval μ i).hasLaw) Finset.univ
  simpa [law, stageSpace, p, μ, homogeneous, sumLaw] using hh.map_eq

/-- The upper tail polynomial times the exponential, in unit-rate time. -/
noncomputable def tail (n : ℕ) (u : ℝ) := (∑ j ∈ Finset.range (n + 1), u ^ j / j.factorial) * exp (-u)

theorem tail_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (tail n) (-(u ^ n / n.factorial) * exp (-u)) u := by
  have de : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-u)) u := by
    simpa using (hasDerivAt_id u).neg.exp
  induction n with
  | zero =>
    have e : tail 0 = fun x => exp (-x) := by funext x; simp [tail]
    simpa [e] using de
  | succ n ih =>
    have hp := ((hasDerivAt_pow (n + 1) u).div_const ((n + 1).factorial : ℝ)).mul de
    have h := ih.add hp
    have e : tail (n + 1) = fun x => tail n x + (x ^ (n + 1) / (n + 1).factorial) * exp (-x) := by
      funext x; simp only [tail, Finset.sum_range_succ _ (n + 1), add_mul]
    rw [e]
    convert! h using 1
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp; ring

/-- Integrate the integer Gamma density to obtain its CDF on both half-lines. -/
theorem gamma_cdf (n : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    cdf (gammaMeasure (n + 1 : ℕ) r) t = if 0 ≤ t then 1 - tail n (r * t) else 0 := by
  rw [cdf_gammaMeasure_eq_integral (by positivity) hr]
  by_cases ht : 0 ≤ t
  · rw [if_pos ht]
    have zeroPart : (∫ x in Iio (0 : ℝ), gammaPDFReal (n + 1 : ℕ) r x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [integer_density, if_neg (not_le.mpr hx)]
    rw [← Iio_union_Icc_eq_Iic ht, setIntegral_union (by exact Set.disjoint_left.mpr (fun _ hx hy => (not_lt.mpr hy.1) hx))
      measurableSet_Icc, zeroPart]
    · rw [setIntegral_congr_fun measurableSet_Icc (g := kernel n r) (fun x hx => by rw [integer_density, if_pos hx.1]),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
      have der (x : ℝ) : HasDerivAt (fun y : ℝ => -tail n (r * y)) (kernel n r x) x := by
        convert! ((tail_deriv n (r * x)).comp x ((hasDerivAt_id x).const_mul r)).neg using 1
        simp only [kernel, mul_pow, pow_succ r n]; ring
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun x _ => der x)
        ((show Continuous (kernel n r) by unfold kernel; fun_prop).intervalIntegrable ..)
      have hzero : tail n 0 = 1 := by
        unfold tail
        rw [Finset.sum_range_succ' _ n]
        simp
      simpa only [mul_zero, hzero, sub_eq_add_neg, neg_neg, zero_add, add_comm] using e
    · exact integrableOn_zero.congr_fun (fun x hx => by rw [integer_density, if_neg (not_le.mpr hx)]) measurableSet_Iio
    · exact ((show Continuous (kernel n r) by unfold kernel; fun_prop).integrableOn_Icc).congr_fun
        (fun x hx => by rw [integer_density, if_pos hx.1]) measurableSet_Icc
  · rw [if_neg ht]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by rw [integer_density, if_neg (by linarith [show x ≤ t from hx])])

/-- Equation (2.2.19), with the textbook rate per stage (n+1) times the
reciprocal of the mean total duration. -/
theorem homogeneous_cdf (n : ℕ) {baseRate : ℝ} (h : 0 < baseRate) (t : ℝ) :
    cdf (law (homogeneous (n + 1) baseRate (Nat.succ_pos _) h)) t =
      if 0 ≤ t then 1 - tail n (((n + 1 : ℕ) : ℝ) * baseRate * t) else 0 := by
  rw [homogeneous_density n h, gamma_cdf _ (by positivity)]

theorem single_stage {r : ℝ} (hr : 0 < r) :
    law (homogeneous 1 r (by decide) hr) = expMeasure r := by
  simpa [expMeasure] using homogeneous_density 0 hr

theorem homogeneous_scv (n : ℕ) {r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    let μ := law (homogeneous n r hn hr)
    variance (fun x : ℝ => x) μ / (∫ x : ℝ, x ∂μ) ^ 2 = 1 / n := by
  dsimp only
  rw [homogeneous_mean, homogeneous_variance]
  field_simp

theorem variance_le_mean_sq {ι : Type*} [Fintype ι] (p : Parameters ι) :
    variance (fun x : ℝ => x) (law p) ≤ (∫ x : ℝ, x ∂law p) ^ 2 := by
  rw [mean, variance_eq]
  simpa only [div_pow, one_pow] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => 1 / p.rate i) (fun i _ => (one_div_pos.mpr (p.rate_pos i)).le)

/-- Gaussian fluctuations of an Erlang sum. Dividing the sum by n gives the
course convention with fixed mean 1/r and variance 1/(n*r^2). -/
theorem centered_sum_gaussian_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) {r : ℝ} (hr : 0 < r)
    (ind : iIndepFun X P) (gap : ∀ i, HasLaw (X i) (expMeasure r) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (sqrt n)⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * (1 / r)))
      Filter.atTop id (fun _ => P) (gaussianReal 0 (1 / r ^ 2).toNNReal) := by
  let := isProbabilityMeasure_expMeasure hr
  have hμ := (gap 0).integral_eq.trans (Exponential.mean hr)
  have hv := (gap 0).variance_eq.trans (Exponential.variance_eq hr)
  have lp : MemLp (X 0) 2 P := ((gap 0).identDistrib HasLaw.id).memLp_iff.mpr
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (Exponential.integrable_power hr 2))
  simpa only [hμ] using tendstoInDistribution_inv_sqrt_mul_sum_sub
    (show HasLaw id (gaussianReal 0 (variance (X 0) P).toNNReal)
      (gaussianReal 0 (1 / r ^ 2).toNNReal) by rw [hv]; exact HasLaw.id)
    lp ind (fun i => (gap i).identDistrib (gap 0))

end LeanQueueingTheory.Probability.Erlang
