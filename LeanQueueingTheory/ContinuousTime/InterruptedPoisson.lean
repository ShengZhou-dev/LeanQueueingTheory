import LeanQueueingTheory.Probability.Hyperexponential
import Mathlib.Analysis.Calculus.MeanValue

/-! # Interrupted Poisson interarrival law from the killed two-state forward equations
The next-arrival clock starts in the on state. Its two transient state
probabilities determine survival at every nonnegative horizon. -/
namespace LeanQueueingTheory.ContinuousTime.InterruptedPoisson
open Set Real MeasureTheory ProbabilityTheory
open LeanQueueingTheory.Probability

structure Rates where
  arrival : ℝ
  off : ℝ
  onRate : ℝ
  arrival_pos : 0 < arrival
  off_pos : 0 < off
  on_pos : 0 < onRate

namespace Rates
variable (r : Rates)

def total := r.arrival + r.off + r.onRate
noncomputable def gap := sqrt (r.total^2 - 4*r.arrival*r.onRate)
noncomputable def fast := (r.total + r.gap)/2
noncomputable def slow := (r.total - r.gap)/2
noncomputable def weight := (r.arrival-r.slow)/(r.fast-r.slow)

private theorem discr : 0 < r.total^2 - 4*r.arrival*r.onRate := by
  dsimp [total]
  nlinarith [sq_nonneg (r.arrival-r.onRate), mul_pos r.arrival_pos r.off_pos,
    mul_pos r.on_pos r.off_pos, sq_pos_of_pos r.off_pos]

theorem ordered : r.slow < r.fast := by
  have hg : 0 < r.gap := sqrt_pos.mpr r.discr
  dsimp [slow,fast]
  linarith

theorem sum_roots : r.fast + r.slow = r.total := by unfold fast slow; ring

theorem prod_roots : r.fast * r.slow = r.arrival*r.onRate := by
  have h : r.gap^2 = r.total^2 - 4*r.arrival*r.onRate := sq_sqrt r.discr.le
  dsimp [fast, slow]
  nlinarith

theorem slow_pos : 0 < r.slow := by
  have hf : 0 < r.fast := by
    have : 0 ≤ r.gap := sqrt_nonneg _
    dsimp [fast, total]
    linarith [r.arrival_pos, r.on_pos, r.off_pos]
  have hp := r.prod_roots
  exact pos_of_mul_pos_right (hp.symm ▸ mul_pos r.arrival_pos r.on_pos) hf.le

theorem bounds : r.slow < r.arrival ∧ r.arrival < r.fast := by
  have h : (r.arrival-r.slow)*(r.arrival-r.fast) < 0 := by
    have hs := congrArg (r.arrival * ·) r.sum_roots
    dsimp [total] at hs
    nlinarith [r.prod_roots, mul_pos r.arrival_pos r.off_pos]
  have ho := r.ordered
  rcases mul_neg_iff.mp h with h|h <;> constructor <;> linarith

theorem weight_bounds : 0 < r.weight ∧ r.weight < 1 := by
  have h := r.bounds
  exact ⟨div_pos (sub_pos.mpr h.1) (sub_pos.mpr r.ordered),
    (div_lt_one (sub_pos.mpr r.ordered)).mpr (by linarith)⟩

/-- Recover the switching rates and active arrival rate from the two-phase fit. -/
theorem recover_rates :
    r.arrival = r.weight*r.fast + (1-r.weight)*r.slow ∧
    r.onRate = r.fast*r.slow/r.arrival ∧
    r.off = r.weight*(1-r.weight)*(r.fast-r.slow)^2/r.arrival := by
  have hd := (sub_pos.mpr r.ordered).ne'
  have ha := r.arrival_pos.ne'
  have hs := r.sum_roots
  unfold total at hs
  refine ⟨?_, ?_, ?_⟩
  · unfold weight
    field_simp [hd]
    ring
  · apply (eq_div_iff ha).mpr
    linarith only [r.prod_roots]
  · apply (eq_div_iff ha).mpr
    calc
      _ = (r.arrival-r.slow)*(r.fast-r.arrival) := by
        linear_combination -r.arrival*hs + r.prod_roots
      _ = _ := by unfold weight; field_simp [hd]; ring

/-- Switching and active rates realizing a nondegenerate two-component mixture. -/
noncomputable def ofMixture (p u v : ℝ) (hp : 0 < p) (hp' : p < 1) (hv : 0 < v) (hu : v < u) : Rates :=
  let a := p*u + (1-p)*v
  have ha : 0 < a := add_pos (mul_pos hp (hv.trans hu)) (mul_pos (sub_pos.mpr hp') hv)
  ⟨a, p*(1-p)*(u-v)^2/a, u*v/a, ha,
    div_pos (mul_pos (mul_pos hp (sub_pos.mpr hp')) (sq_pos_of_pos (sub_pos.mpr hu))) ha,
    div_pos (mul_pos (hv.trans hu) hv) ha⟩

theorem ofMixture_parameters {p u v : ℝ} (hp : 0 < p) (hp' : p < 1) (hv : 0 < v) (hu : v < u) :
    let s := ofMixture p u v hp hp' hv hu
    s.fast = u ∧ s.slow = v ∧ s.weight = p := by
  intro s
  have ha := s.arrival_pos.ne'
  change p*u + (1-p)*v ≠ 0 at ha
  have hsum : s.total = u+v := by
    dsimp [s, total, ofMixture]
    field_simp [ha]
    ring
  have hprod : s.arrival*s.onRate = u*v := by
    dsimp [s, ofMixture]
    field_simp [ha]
  have hg : s.gap = u-v := by
    unfold gap
    rw [hsum, show 4*s.arrival*s.onRate = 4*(u*v) by rw [← hprod]; ring,
      show (u+v)^2-4*(u*v) = (u-v)^2 by ring, Real.sqrt_sq (sub_nonneg.mpr hu.le)]
  have hf : s.fast = u := by rw [fast, hsum, hg]; ring
  have hs : s.slow = v := by rw [slow, hsum, hg]; ring
  refine ⟨hf, hs, ?_⟩
  rw [weight, hf, hs, div_eq_iff (sub_ne_zero.mpr hu.ne')]
  change p*u + (1-p)*v - v = _
  ring

noncomputable def mixture : Hyperexponential.Parameters Bool where
  weight b := if b then ⟨r.weight,r.weight_bounds.1.le⟩ else
    ⟨1-r.weight, sub_nonneg.mpr r.weight_bounds.2.le⟩
  normalized := by
    rw [Fintype.sum_bool]
    apply NNReal.eq
    change r.weight + (1-r.weight) = 1
    ring
  rate b := if b then r.fast else r.slow
  rate_pos b := by cases b <;> simp [r.slow_pos, r.slow_pos.trans r.ordered]

end Rates

/-- Transient probabilities before the next arrival. Switching to off does not
absorb the process. Only an arrival in the on state absorbs it. -/
structure Forward (r : Rates) where
  active : ℝ → ℝ
  silent : ℝ → ℝ
  active_zero : active 0 = 1
  silent_zero : silent 0 = 0
  active_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt active
    (-(r.arrival + r.off) * active t + r.onRate * silent t) (Ici 0) t
  silent_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt silent
    (r.off * active t - r.onRate * silent t) (Ici 0) t

private theorem mode {r : Rates} (F : Forward r) (u v : ℝ)
    (hs : u+v=r.total) (hp : u*v=r.arrival*r.onRate) {t : ℝ} (ht : 0 ≤ t) :
    r.arrival * F.active t - v * (F.active t + F.silent t) =
      (r.arrival-v) * exp (-(u*t)) := by
  let g (x : ℝ) := exp (u*x) * (r.arrival * F.active x - v * (F.active x + F.silent x))
  have hd (x : ℝ) (hx : x ∈ Ici 0) : HasDerivWithinAt g 0 (Ici 0) x := by
    have he := (((hasDerivAt_id x).const_mul u).exp).hasDerivWithinAt (s := Ici 0)
    have ha := F.active_deriv x hx
    have hb := F.silent_deriv x hx
    have hh := he.mul ((ha.const_mul r.arrival).sub ((ha.add hb).const_mul v))
    convert! hh using 1
    dsimp [Rates.total] at hs
    simp only [id_eq, mul_one, Pi.sub_apply, Pi.add_apply]
    linear_combination (norm := ring_nf)
      -(exp (u*x)*r.arrival*F.active x)*hs +
      exp (u*x)*(F.active x + F.silent x)*hp
  have he := constant_of_has_deriv_right_zero
    (fun x (hx : x ∈ Icc 0 t) => (hd x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun x (hx : x ∈ Ico 0 t) => (hd x hx.1).mono (Ici_subset_Ici.mpr hx.1))
    t (right_mem_Icc.mpr ht)
  simp only [g, mul_zero, exp_zero, F.active_zero, F.silent_zero, add_zero, mul_one, one_mul] at he
  rw [exp_neg]
  apply (eq_mul_inv_iff_mul_eq₀ (exp_pos _).ne').mpr
  simpa only [mul_comm] using he

/-- Survival from the forward equations equals the tail of the two-phase mixture. -/
theorem survival_eq_mixture {r : Rates} (F : Forward r) {t : ℝ} (ht : 0 ≤ t) :
    F.active t + F.silent t = (Hyperexponential.law r.mixture).real (Ioi t) := by
  have h1 := mode F r.fast r.slow r.sum_roots r.prod_roots ht
  have h2 := mode F r.slow r.fast (by rw [add_comm, r.sum_roots])
    (by rw [mul_comm, r.prod_roots]) ht
  rw [Hyperexponential.survival _ ht, Fintype.sum_bool]
  change _ = r.weight * exp (-(r.fast*t)) + (1-r.weight)*exp (-(r.slow*t))
  unfold Rates.weight
  field_simp [(sub_pos.mpr r.ordered).ne']
  linarith only [h1,h2]

end LeanQueueingTheory.ContinuousTime.InterruptedPoisson
