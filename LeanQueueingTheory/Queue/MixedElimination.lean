import LeanQueueingTheory.Queue.MixedTransform

/-! # Solving the phase generating functions and their interior cancellation equations -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open MeasureTheory Set
variable {s : ℕ} (P : Pool s)

/-- Denominator and numerator after eliminating the next `n` phases. The latter
uses only probabilities of states with a free server. -/
noncomputable def denominator (z : ℝ) (j n : ℕ) := ∏ i ∈ Finset.range n,P.diagonal (j+i) z
noncomputable def numerator (π : Measure (Population s)) (z : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => P.boundary π j z*P.denominator z (j+1) n+P.next j z*numerator π z (j+1) n
termination_by n => n

private theorem den_succ (z : ℝ) (j n : ℕ) : P.denominator z j (n+1)=P.diagonal j z*P.denominator z (j+1) n := by
  rw [denominator,Finset.prod_range_succ']; simp [denominator,Nat.add_comm,Nat.add_left_comm,mul_comm]

theorem eliminated (π : Measure (Population s)) [IsProbabilityMeasure π] (inv : P.events.kernel.Invariant π)
    {z : ℝ} (hz : z∈Icc 0 1) (j n : ℕ) (stop : j+n=s+1) :
    P.denominator z j n*pgf π j z=P.numerator π z j n := by
  induction n generalizing j with
  | zero => simp only [Nat.add_zero] at stop; rw [stop,pgf_end,mul_zero,numerator]
  | succ n ih =>
    rw [P.den_succ,numerator]
    have a := P.pgf_equation π inv j hz
    have b := ih (j+1) (by omega)
    linear_combination P.denominator z (j+1) n*a + P.next j z*b

theorem solution (π : Measure (Population s)) [IsProbabilityMeasure π] (inv : P.events.kernel.Invariant π)
    {z : ℝ} (hz : z∈Icc 0 1) (j : ℕ) (hj : j≤s) (regular : P.denominator z j (s+1-j)≠0) :
    pgf π j z=P.numerator π z j (s+1-j)/P.denominator z j (s+1-j) := by
  apply (eq_div_iff regular).mpr; rw [mul_comm]; exact P.eliminated π inv hz _ _ (by omega)

theorem cancellation (π : Measure (Population s)) [IsProbabilityMeasure π] (inv : P.events.kernel.Invariant π)
    {z : ℝ} (hz : z∈Icc 0 1) (j : ℕ) (hj : j≤s) (root : P.diagonal j z=0) :
    P.numerator π z j (s+1-j)=0 := by
  rw [←P.eliminated π inv hz j _ (by omega),show s+1-j=(s-j)+1 by omega,P.den_succ,root,zero_mul,zero_mul]

/-- The quadratic root in (4.3.11), rationalized to include zero delay arrival rate. -/
noncomputable def root (j : ℕ) :=
  let q : ℝ := ((s-j:ℕ):ℝ)*P.delayService
  let b : ℝ := (j:ℝ)*P.lossService
  let L : ℝ := P.delayArrival+q+b
  2*q/(L+Real.sqrt (L^2-4*P.delayArrival*q))

theorem interior_root (j : ℕ) (hj : 0<j) (hs : j<s) :
    P.root j ∈ Ioo 0 1 ∧ P.diagonal j (P.root j)=0 := by
  let r : ℝ := P.delayArrival
  let q : ℝ := ((s-j:ℕ):ℝ)*P.delayService
  let b : ℝ := (j:ℝ)*P.lossService
  let L := r+q+b
  have hq : 0<q := mul_pos (Nat.cast_pos.mpr (by omega)) P.delay_pos
  have hb : 0<b := mul_pos (Nat.cast_pos.mpr hj) P.loss_pos
  have hr : 0≤r := P.delayArrival.coe_nonneg
  have hL : 0<L := by dsimp [L]; linarith
  have discr : 0 ≤ L^2-4*r*q := by dsimp [L]; nlinarith [sq_nonneg (r-q),mul_nonneg (add_nonneg hr hq.le) hb.le,sq_nonneg b]
  let d := Real.sqrt (L^2-4*r*q)
  have hd : 0≤d := Real.sqrt_nonneg _
  have sq : d^2=L^2-4*r*q := Real.sq_sqrt discr
  have hp : 0<L+d := by linarith
  have ls : 2*q-L<d := by
    by_contra! h; have prod := mul_nonneg (sub_nonneg.mpr h) (show 0≤2*q-L+d by linarith)
    dsimp [L] at sq prod; nlinarith only [sq,prod,mul_pos hq hb]
  change (2*q/(L+d) ∈ Ioo 0 1) ∧ r*(2*q/(L+d))*(1-2*q/(L+d))+q*(2*q/(L+d)-1)+b*(2*q/(L+d))=0
  refine ⟨⟨by positivity,(div_lt_one hp).mpr (by linarith)⟩,?_⟩
  field_simp [hp.ne']; dsimp [L] at *; linear_combination -q*sq

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool
