import LeanQueueingTheory.Markov.FiniteSemigroup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exact transient law of the single-server loss queue (4.2.73–76)
False represents an empty system and true an occupied server.
-/
namespace LeanQueueingTheory.Queue.TwoStateTransient
open Set Filter Real Matrix
open scoped Topology
open LeanQueueingTheory.Markov

variable (M : FiniteSemigroup Bool) (arrival service : ℝ)
  (ha : 0 ≤ arrival) (hs : 0 < service)

include ha hs in
theorem busy (h₀ : M.generator false true = arrival) (h₁ : M.generator true true = -service)
    (i : Bool) (hc : ContinuousOn (fun u => M.transition u i true) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    M.transition t i true = arrival/(arrival+service) +
      ((if i then 1 else 0) - arrival/(arrival+service)) * exp (-((arrival+service)*t)) := by
  let r := arrival+service
  let p := arrival/r
  have hr : 0 < r := add_pos_of_nonneg_of_pos ha hs
  have hp : p*r = arrival := div_mul_cancel₀ _ hr.ne'
  let b := fun t => M.transition t i true
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt b (arrival-r*b x) (Ici x) x := by
    have hh := M.forward hx i true
    have hrow := sum_row_of_mem_rowStochastic (M.stochastic _ hx) i
    rw [Fintype.sum_bool] at hrow
    simpa only [Matrix.mul_apply, Fintype.sum_bool, h₀, h₁, b, r, show
        M.transition x i true * -service + M.transition x i false * arrival =
          arrival-(arrival+service)*M.transition x i true by linear_combination arrival*hrow] using hh
  let g := fun x => exp (r*x)*(b x - p)
  have hg (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt g 0 (Ici x) x := by
    have he := (((hasDerivAt_id x).const_mul r).exp).hasDerivWithinAt (s := Ici x)
    convert! he.mul ((hd x hx).sub_const p) using 1
    dsimp
    linear_combination exp (r*x)*hp
  have hcont := fun x (hx : x ∈ Icc 0 t) => by
    have he : ContinuousWithinAt g (Icc 0 t) x := by
      apply ContinuousWithinAt.mul
      · fun_prop
      · apply ContinuousWithinAt.sub _ continuousWithinAt_const
        exact (hc x hx.1).mono Icc_subset_Ici_self
    exact he
  have he := constant_of_has_deriv_right_zero hcont (fun x (hx : x ∈ Ico 0 t) => hg x hx.1)
    t (right_mem_Icc.mpr ht)
  have hi : b 0 = if i then 1 else 0 := by cases i <;> simp [b,M.identity]
  simp only [g, hi, mul_zero, exp_zero, one_mul] at he
  change b t = p + _ * exp (-(r*t))
  rw [exp_neg]
  have hh : b t - p = ((if i then 1 else 0)-p)*(exp (r*t))⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (exp_pos _).ne').mpr (by linarith only [he])
  change b t = p + ((if i then 1 else 0)-p)*(exp (r*t))⁻¹
  linarith only [hh]

end LeanQueueingTheory.Queue.TwoStateTransient
