import LeanQueueingTheory.Queue.FluidDiffusion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The absorbing diffusion boundary with reinjection at level one

The stationary law has an atom at zero. On either side of one the current
is constant. Its jump accounts for the flux reentering the interior.
-/
namespace LeanQueueingTheory.Queue.Approximation.Reentry
open MeasureTheory Set Real Filter
open scoped ENNReal Topology
noncomputable section
def lower (r g x : ℝ) := r*(1-exp (-g*x))
def upper (r g x : ℝ) := r*(exp g-1)*exp (-g*x)

def density (r g x : ℝ) := if x ≤ 0 then 0 else if x ≤ 1 then lower r g x else upper r g x

theorem at_one (r g : ℝ) : lower r g 1 = upper r g 1 := by
  have eq := Real.exp_add g (-g)
  rw [add_neg_cancel,Real.exp_zero] at eq
  simp only [lower,upper,mul_one]
  linear_combination r*eq

private theorem deriv_lower (r g x : ℝ) : HasDerivAt (lower r g) (r*g*exp (-g*x)) x := by
  convert! (((((hasDerivAt_id x).const_mul (-g)).exp).const_sub 1).const_mul r) using 1
  dsimp; ring

private theorem deriv_upper (r g x : ℝ) : HasDerivAt (upper r g) (-g*upper r g x) x := by
  convert! ((((hasDerivAt_id x).const_mul (-g)).exp).const_mul (r*(exp g-1))) using 1
  dsimp [upper]; ring

private theorem current_lower {m v r g : ℝ} (scale : g*v = -2*m) (x : ℝ) :
    m*lower r g x - v/2*(r*g*exp (-g*x)) = m*r := by
  unfold lower; linear_combination -(r*exp (-g*x)/2)*scale

private theorem current_upper {m v r g : ℝ} (scale : g*v = -2*m) (x : ℝ) :
    m*upper r g x - v/2*(-g*upper r g x) = 0 := by
  linear_combination (upper r g x/2)*scale

/-- Weak stationary forward equation. The atom waits at zero with departure
rate a, then jumps to one. Test functions may end at any R above their support. -/
theorem absorbing_balance {m v a r g R : ℝ} (scale : g*v = -2*m) (flow : a*(1-r) = -m*r)
    (_lo : 1 ≤ R) {φ ψ χ : ℝ → ℝ} (dφ : ∀ x, HasDerivAt φ (ψ x) x)
    (dψ : ∀ x, HasDerivAt ψ (χ x) x) (cχ : Continuous χ) (endDeriv : ψ R = 0) :
    (∫ x in (0:ℝ)..1, lower r g x*(m*ψ x+v/2*χ x)) +
    (∫ x in (1:ℝ)..R, upper r g x*(m*ψ x+v/2*χ x)) + a*(1-r)*(φ 1-φ 0) = 0 := by
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (dψ x).continuousAt
  have primitive (f d : ℝ → ℝ) (J : ℝ) (df : ∀ x, HasDerivAt f (d x) x)
      (flux : ∀ x, m*f x-v/2*d x=J) (x : ℝ) :
      HasDerivAt (fun t => v/2*f t*ψ t+J*φ t) (f x*(m*ψ x+v/2*χ x)) x := by
    convert! ((((df x).const_mul (v/2)).mul (dψ x)).add ((dφ x).const_mul J)) using 1
    linear_combination ψ x * flux x
  have integ (f : ℝ → ℝ) (cf : Continuous f) (b c : ℝ) :
      IntervalIntegrable (fun x => f x*(m*ψ x+v/2*χ x)) volume b c :=
    (cf.mul ((continuous_const.mul cψ).add (continuous_const.mul cχ))).intervalIntegrable ..
  have left := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => primitive (lower r g) _ (m*r) (deriv_lower r g) (current_lower scale) x)
    (integ _ (continuous_iff_continuousAt.mpr fun x => (deriv_lower r g x).continuousAt) _ _)
  have right := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := R)
    (fun x _ => primitive (upper r g) _ 0 (deriv_upper r g) (current_upper scale) x)
    (integ _ (continuous_iff_continuousAt.mpr fun x => (deriv_upper r g x).continuousAt) _ _)
  rw [left,right,flow,at_one,endDeriv,show lower r g 0=0 by simp [lower]]
  ring

private theorem upper_tail {g : ℝ} (hg : 0 < g) (r t : ℝ) :
    (∫ x in Ioi t, upper r g x) = upper r g t / g := by
  simp only [upper,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hg)]
  ring

private theorem lower_mass {g : ℝ} (hg : 0 < g) (r : ℝ) :
    (∫ x in Ioc (0:ℝ) 1, lower r g x) = r/g*(g+exp (-g)-1) := by
  let F := fun x => r*(x+exp (-g*x)/g)
  have der (x) : HasDerivAt F (lower r g x) x := by
    convert! (((hasDerivAt_id x).add ((((hasDerivAt_id x).const_mul (-g)).exp).div_const g)).const_mul r) using 1
    unfold lower; dsimp; field_simp; ring
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => der x) ((continuous_iff_continuousAt.mpr fun x => (deriv_lower r g x).continuousAt).intervalIntegrable ..)]
  simp [F]; field_simp

private theorem nonneg {r g : ℝ} (hr : 0 ≤ r) (hg : 0 < g) : ∀ x, 0 ≤ density r g x := by
  intro x
  unfold density
  split <;> rename_i hx
  · exact le_rfl
  · split
    · exact mul_nonneg hr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [neg_mul g x])))
    · exact mul_nonneg (mul_nonneg hr (sub_nonneg.mpr (Real.one_le_exp hg.le))) (exp_pos _).le

private theorem measurable_density (r g : ℝ) : Measurable (density r g) := by
  unfold density
  apply Measurable.ite (measurableSet_Iic (a := 0)) measurable_const
  apply Measurable.ite (measurableSet_Iic (a := 1))
  · unfold lower; fun_prop
  · unfold upper; fun_prop

def law (r g : ℝ) : Measure ℝ := ENNReal.ofReal (1-r) • Measure.dirac 0 +
  volume.withDensity (fun x => ENNReal.ofReal (density r g x))

private theorem upper_integrable {g : ℝ} (hg : 0 < g) (r t : ℝ) : IntegrableOn (upper r g) (Ioi t) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hg) t).const_mul _

private theorem cut_lower (r g : ℝ) (x : ℝ) (hx : x ∈ Ioc 0 1) : density r g x = lower r g x := by
  simp [density,not_le.mpr hx.1,hx.2]

private theorem cut_upper (r g : ℝ) (x : ℝ) (hx : x ∈ Ioi 1) : density r g x = upper r g x := by
  change 1 < x at hx
  simp [density,not_le.mpr (lt_trans zero_lt_one hx),not_le.mpr hx]

/-- The continuous part carries exactly the busy probability. -/
theorem interior_mass {g : ℝ} (hg : 0 < g) (r : ℝ) :
    (∫ x in Ioi 0, density r g x) = r := by
  have c : Continuous (lower r g) := continuous_iff_continuousAt.mpr fun x => (deriv_lower r g x).continuousAt
  have ls : IntegrableOn (lower r g) (Ioc 0 1) volume := c.integrableOn_Ioc
  have rs := upper_integrable hg r 1
  rw [← Ioc_union_Ioi_eq_Ioi (a := (0:ℝ)) (b := 1) zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (ls.congr_fun (fun x hx => (cut_lower r g x hx).symm) measurableSet_Ioc)
      (rs.congr_fun (fun x hx => (cut_upper r g x hx).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc (cut_lower r g),setIntegral_congr_fun measurableSet_Ioi (cut_upper r g),
    lower_mass hg,upper_tail hg,← at_one]
  simp only [lower,mul_one]; field_simp; ring

private theorem integrable_density {g : ℝ} (hg : 0 < g) (r : ℝ) : Integrable (density r g) := by
  have l : IntegrableOn (lower r g) (Ioc 0 1) volume :=
    (continuous_iff_continuousAt.mpr fun x => (deriv_lower r g x).continuousAt).integrableOn_Ioc
  have a : IntegrableOn (density r g) (Iic 0) volume :=
    (integrable_zero _ _ _).integrableOn.congr_fun (fun x (hx : x ≤ 0) => by simp [density,hx]) measurableSet_Iic
  have b := l.congr_fun (fun x hx => (cut_lower r g x hx).symm) measurableSet_Ioc
  have c := (upper_integrable hg r 1).congr_fun (fun x hx => (cut_upper r g x hx).symm) measurableSet_Ioi
  apply integrableOn_univ.mp
  simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one,Iic_union_Ioi] using a.union (b.union c)

private theorem measure_set {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) (s : Set ℝ) (hs : MeasurableSet s) :
    law r g s = ENNReal.ofReal (1-r) * Measure.dirac (0:ℝ) s + ENNReal.ofReal (∫ x in s, density r g x) := by
  rw [law,Measure.add_apply,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal (integrable_density hg r).integrableOn (ae_of_all _ (nonneg hr hg))]

theorem probability {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) (hr' : r ≤ 1) : IsProbabilityMeasure (law r g) := by
  constructor
  rw [measure_set hg hr _ MeasurableSet.univ,measure_univ,mul_one]
  have left : (∫ x in Iic 0, density r g x) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ => 0) (fun x (h : x ≤ 0) => by simp [density,h])]
    simp
  rw [← Iic_union_Ioi (a := (0:ℝ)),setIntegral_union (show Disjoint (Iic (0:ℝ)) (Ioi 0) from Set.disjoint_left.mpr fun x (h1 : x ≤ 0) (h2 : 0 < x) => (not_lt.mpr h1) h2)
    measurableSet_Ioi (integrable_density hg r).integrableOn (integrable_density hg r).integrableOn,left,
    interior_mass hg,zero_add,← ENNReal.ofReal_add (sub_nonneg.mpr hr') hr]
  simp

theorem idle_atom {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) :
    law r g {0} = ENNReal.ofReal (1-r) := by
  rw [measure_set hg hr _ (measurableSet_singleton _)]
  simp

theorem first_bin {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) :
    law r g (Ioc 0 1) = ENNReal.ofReal (r/g*(g+exp (-g)-1)) := by
  rw [measure_set hg hr _ measurableSet_Ioc,setIntegral_congr_fun measurableSet_Ioc (cut_lower r g),lower_mass hg]
  simp

theorem later_bin {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) {x : ℝ} (hx : 1 ≤ x) :
    law r g (Ioc x (x+1)) = ENNReal.ofReal (r/g*exp (-g*(x+1))*(exp g-1)^2) := by
  rw [measure_set hg hr _ measurableSet_Ioc,Measure.dirac_apply' _ measurableSet_Ioc,
    indicator_of_notMem (show (0:ℝ) ∉ Ioc x (x+1) by intro h; linarith [h.1]),mul_zero,zero_add]
  apply congrArg ENNReal.ofReal
  rw [setIntegral_congr_fun measurableSet_Ioc (g := upper r g) (fun z hz => cut_upper r g z (hx.trans_lt hz.1))]
  have ht := upper_tail hg r x
  have incl : x ≤ x+1 := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi incl,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    ((upper_integrable hg r x).mono_set (fun _ h => h.1)) (upper_integrable hg r _),upper_tail hg] at ht
  have e : exp (-g*x) = exp (-g*(x+1))*exp g := by rw [← Real.exp_add]; congr 1; ring
  unfold upper at ht
  rw [e] at ht
  unfold upper
  linear_combination ht

theorem busy_tail {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) (n : ℕ) :
    (law r g).real (Ioi ((n:ℝ)+1)) = r/g*(1-exp (-g))*exp (-g)^n := by
  rw [measureReal_def,measure_set hg hr _ measurableSet_Ioi]
  have outside : (0:ℝ) ∉ Ioi ((n:ℝ)+1) := by change ¬ (n:ℝ)+1 < 0; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Measure.dirac_apply' _ measurableSet_Ioi,indicator_of_notMem outside,mul_zero,zero_add,
    setIntegral_congr_fun measurableSet_Ioi (g := upper r g) (fun z hz => cut_upper r g z (by
      change (n:ℝ)+1 < z at hz; change 1 < z; linarith [Nat.cast_nonneg (α := ℝ) n])),upper_tail hg]
  have hu : 0 ≤ upper r g ((n:ℝ)+1)/g := div_nonneg (mul_nonneg (mul_nonneg hr
    (sub_nonneg.mpr (Real.one_le_exp hg.le))) (exp_pos _).le) hg.le
  rw [ENNReal.toReal_ofReal hu]
  have e : exp (-g*(n:ℝ)) = exp (-g)^n := by rw [← Real.exp_nat_mul]; congr 1; ring
  have cancel : exp g * exp (-g) = 1 := by rw [← Real.exp_add,add_neg_cancel,exp_zero]
  simp only [upper,mul_add,mul_one,Real.exp_add,e]
  have factor : (exp g-1)*exp (-g) = 1-exp (-g) := by rw [sub_mul,cancel,one_mul]
  rw [← factor]
  ring

private theorem sum_tail (f : ℕ → ℝ) {r c q : ℝ} (h : ‖q‖ < 1) (zero : f 0 = r)
    (tail : ∀ n, f (n+1)=c*q^n) : (∑' n, f n) = r+c*(1-q)⁻¹ := by
  have hs : HasSum (fun n : ℕ => f (n+1)) (c*(1-q)⁻¹) := by
    simpa only [tail] using (hasSum_geometric_of_norm_lt_one h).mul_left c
  exact (tsum_eq_zero_add' hs.summable).trans (congrArg₂ (·+·) zero hs.tsum_eq)

/-- Summing the discretized tails gives the mean of the ceiling-bin count. -/
theorem binned_mean {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) :
    (∑' n : ℕ, (law r g).real (Ioi (n:ℝ))) = r*(1+1/g) := by
  have zero : (law r g).real (Ioi 0) = r := by
    rw [measureReal_def,measure_set hg hr _ measurableSet_Ioi,interior_mass hg]
    simp [ENNReal.toReal_ofReal hr]
  have norm : ‖exp (-g)‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hg)
  have z : (law r g).real (Ioi ((0:ℕ):ℝ)) = r := by simpa only [Nat.cast_zero] using zero
  have t (n : ℕ) : (law r g).real (Ioi ((n+1:ℕ):ℝ)) = r/g*(1-exp (-g))*exp (-g)^n := by
    rw [Nat.cast_add,Nat.cast_one]; exact busy_tail hg hr n
  have nz : 1-exp (-g) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hg))).ne'
  calc
    _ = r+(r/g*(1-exp (-g)))*(1-exp (-g))⁻¹ := sum_tail (fun n : ℕ => (law r g).real (Ioi (n:ℝ))) norm z t
    _ = _ := by rw [mul_assoc,mul_inv_cancel₀ nz,mul_one]; ring

end
end LeanQueueingTheory.Queue.Approximation.Reentry
