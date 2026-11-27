import LeanQueueingTheory.Probability.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # First- and second-order queue approximations (§8.1)

The unreflected net input uses potential service. The stationary reflected
diffusion with negative drift has an exponential density; integrating it over
unit cells gives the textbook geometric approximation.
-/
namespace LeanQueueingTheory.Queue.Approximation
open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology

/-- First-order approximation from functional laws of large numbers at a
fixed time. The same subtraction works for every observation time. -/
theorem net_fluid_limit {L : Type*} {l : Filter L} {A D : L → ℝ} {a d : ℝ}
    (ha : Tendsto A l (𝓝 a)) (hd : Tendsto D l (𝓝 d)) :
    Tendsto (fun n => A n - D n) l (𝓝 (a-d)) := ha.sub hd

theorem fluid_derivative (arr dep : ℝ → ℝ) (ha : Continuous arr) (hd : Continuous dep)
    (initial t : ℝ) :
    HasDerivAt (fun t => initial + ∫ u in (0:ℝ)..t, arr u-dep u) (arr t-dep t) t := by
  have cont := ha.sub hd
  exact (intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 t)
    cont.aestronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt).const_add initial

/-- Reflection of constant-rate net input at the empty boundary, including
the drain-down from a nonempty initial condition. -/
theorem fluid_reflection (q a d t : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    IsLeast {y : ℝ | ∃ k : ℝ, 0 ≤ k ∧ (∀ u ∈ Icc 0 t, 0 ≤ q+(a-d)*u+k) ∧
      y = q+(a-d)*t+k} (max 0 (q+(a-d)*t)) := by
  let k := max 0 (-(q+(a-d)*t))
  refine ⟨⟨k,le_max_left _ _,?_,by dsimp [k]; grind⟩,?_⟩
  · intro u hu
    rcases le_total d a with h | h
    · exact add_nonneg (add_nonneg hq (mul_nonneg (sub_nonneg.mpr h) hu.1)) (le_max_left _ _)
    · have e := mul_le_mul_of_nonpos_left hu.2 (sub_nonpos.mpr h)
      have lower := le_max_right (0:ℝ) (-(q+(a-d)*t))
      dsimp [k]; linarith
  · rintro y ⟨k',hk',h,rfl⟩
    exact max_le (h t ⟨ht,le_rfl⟩) (le_add_of_nonneg_right hk')

/-- Independent Gaussian approximations to renewal counts give (8.1.3–4)
for the *unreflected* net input at a fixed time. -/
theorem gaussian_net {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {A D : Ω → ℝ}
    (ind : IndepFun A D P) (a d va vd t : ℝ≥0)
    (arr : HasLaw A (gaussianReal ((a:ℝ)*t) (va*a^3*t)) P)
    (dep : HasLaw D (gaussianReal ((d:ℝ)*t) (vd*d^3*t)) P) :
    P.map (fun ω => A ω - D ω) = gaussianReal (((a:ℝ)-d)*t) ((va*a^3+vd*d^3)*t) := by
  have hin : IndepFun A (-D) P := ind.comp measurable_id measurable_neg
  have hh := gaussianReal_add_gaussianReal_of_indepFun hin arr.map_eq (gaussianReal_neg dep).map_eq
  simpa [Pi.add_def,Pi.neg_def,sub_eq_add_neg,add_mul] using hh

/-- Zero probability flux, (8.1.6–7), at every point including the reflecting
boundary. The rate is positive when drift is negative and variance positive. -/
theorem reflecting_flux {m v : ℝ} (hm : m < 0) (hv : 0 < v) (x : ℝ) :
    let g := -2*m/v
    0 < g ∧ m*(g*exp (-g*x)) - v/2*deriv (fun y => g*exp (-g*y)) x = 0 := by
  let g := -2*m/v
  have der : HasDerivAt (fun y => g*exp (-g*y)) (g*(exp (-g*x)*(-g))) x := by
    simpa only [id_eq,mul_one] using ((((hasDerivAt_id x).const_mul (-g)).exp).const_mul g)
  change 0 < g ∧ _
  refine ⟨div_pos (by linarith) hv,?_⟩
  change m*(g*exp (-g*x)) - v/2*deriv (fun y => g*exp (-g*y)) x = 0
  rw [der.deriv]
  have e : g*v = -2*m := div_mul_cancel₀ _ hv.ne'
  linear_combination (g*exp (-g*x)/2)*e

/-- Integrating the stationary exponential law over the i-th unit cell
gives geometric singleton probabilities (8.1.8). -/
theorem reflecting_bin {g : ℝ} (hg : 0 < g) (n : ℕ) :
    (expMeasure g).real (Ioc (n:ℝ) (n+1:ℝ)) =
      exp (-g)^n*(1-exp (-g)) := by
  let := isProbabilityMeasure_expMeasure hg
  have he : Ioc (n:ℝ) (n+1:ℝ) ∪ Ioi (n+1:ℝ) = Ioi (n:ℝ) := Ioc_union_Ioi_eq_Ioi (by linarith)
  have e := congrArg ((expMeasure g).real) he
  rw [measureReal_union Ioc_disjoint_Ioi_same measurableSet_Ioi,Probability.Exponential.survival hg (by positivity),
    Probability.Exponential.survival hg (Nat.cast_nonneg _)] at e
  have en : exp (-(g*(n:ℝ))) = exp (-g)^n := by rw [←Real.exp_nat_mul]; congr 1; ring
  rw [mul_add,mul_one,neg_add,Real.exp_add,en] at e
  linarith

end LeanQueueingTheory.Queue.Approximation
