import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-! # The nonnegative rate-matrix iteration for a quasi-birth-death chain

With U = B(-A)⁻¹ and V = D(-A)⁻¹, the rate equation in the homogeneous
levels takes the form R = U + R² V. Iteration from zero gives its least
nonnegative solution whenever it has a finite nonnegative supersolution.
-/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath
open Filter Set
open scoped Topology
variable {I : Type*} [Fintype I]
abbrev Block (I : Type*) := Matrix I I ℝ

/-- Entrywise comparison of rate blocks. -/
def EntrywiseLE (X Y : Block I) : Prop := ∀ i j, X i j ≤ Y i j
local infix:50 " ≼ " => EntrywiseLE

def step (U V X : Block I) : Block I := U + X * X * V

def iterate (U V : Block I) : ℕ → Block I
  | 0 => 0
  | n + 1 => step U V (iterate U V n)

private theorem product_le {X Y Z W : Block I}
    (hX : 0 ≼ X) (hZ : 0 ≼ Z) (hXY : X ≼ Y) (hZW : Z ≼ W) :
    X * Z ≼ Y * W := by
  intro i j
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul (hXY i k) (hZW k j) (hZ k j) ((hX i k).trans (hXY i k))

private theorem product_nonneg {X Y : Block I} (hX : 0 ≼ X) (hY : 0 ≼ Y) :
    0 ≼ X * Y := by
  intro i j
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hX i k) (hY k j)

private theorem step_le (U : Block I) {V X Y : Block I} (hV : 0 ≼ V)
    (hX : 0 ≼ X) (hXY : X ≼ Y) : step U V X ≼ step U V Y :=
  fun i j => add_le_add_right (product_le (product_nonneg hX hX) hV
    (product_le hX hX hXY hXY) (fun _ _ => le_rfl) i j) (U i j)

private theorem iterate_nonneg {U V : Block I} (hU : 0 ≼ U) (hV : 0 ≼ V) :
    ∀ n, 0 ≼ iterate U V n
  | 0 => fun _ _ => le_rfl
  | n+1 => fun i j => add_nonneg (hU i j) (product_nonneg
      (product_nonneg (iterate_nonneg hU hV n) (iterate_nonneg hU hV n)) hV i j)

private theorem iterate_mono {U V : Block I} (hU : 0 ≼ U) (hV : 0 ≼ V) :
    ∀ n, iterate U V n ≼ iterate U V (n+1)
  | 0 => iterate_nonneg hU hV 1
  | n+1 => step_le U hV (iterate_nonneg hU hV n) (iterate_mono hU hV n)

private theorem iterate_below {U V S : Block I} (hU : 0 ≼ U) (hV : 0 ≼ V)
    (hS : 0 ≼ S) (hs : step U V S ≼ S) : ∀ n, iterate U V n ≼ S
  | 0 => hS
  | n+1 => fun i j => (step_le U hV (iterate_nonneg hU hV n)
      (iterate_below hU hV hS hs n) i j).trans (hs i j)

/-- Entrywise convergence, the fixed-point equation and minimality use one
finite supersolution. No assertion about boundary states is needed. -/
theorem zero_start_least {U V S : Block I} (hU : 0 ≼ U) (hV : 0 ≼ V)
    (hS : 0 ≼ S) (hs : step U V S ≼ S) :
    ∃ R : Block I, Tendsto (iterate U V) atTop (𝓝 R) ∧ 0 ≼ R ∧ step U V R = R ∧
      ∀ T : Block I, 0 ≼ T → step U V T ≼ T → R ≼ T := by
  let R : Block I := fun i j => ⨆ n, iterate U V n i j
  have hbd (i j : I) : BddAbove (range (fun n => iterate U V n i j)) :=
    ⟨S i j, by rintro _ ⟨n,rfl⟩; exact iterate_below hU hV hS hs n i j⟩
  have ht : Tendsto (iterate U V) atTop (𝓝 R) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => iterate_mono hU hV n i j)) (hbd i j)
  have hc : Continuous (step U V) :=
    continuous_const.add ((continuous_id.mul continuous_id).mul continuous_const)
  have ht' : Tendsto (fun n => iterate U V (n+1)) atTop (𝓝 R) :=
    ht.comp (tendsto_add_atTop_nat 1)
  refine ⟨R, ht, ?_, tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht) ht', ?_⟩
  · intro i j
    exact le_ciSup (hbd i j) 0
  · intro T hT hsT i j
    exact ciSup_le fun n => iterate_below hU hV hT hsT n i j

variable [DecidableEq I]

/-- Multiplying on the right by the two-sided inverse of -A gives the
nonnegative iteration form of the rate equation. -/
theorem fixed_iff_quadratic (A B D J R : Block I)
    (h₁ : J * (-A) = 1) (h₂ : (-A) * J = 1) :
    step (B * J) (D * J) R = R ↔ R ^ 2 * D + R * A + B = 0 := by
  have hstep : step (B*J) (D*J) R = (B+R^2*D)*J := by
    simp [step, pow_two, add_mul, mul_assoc]
  have halg : R^2*D+R*A+B = 0 ↔ B+R^2*D = R*(-A) := by
    rw [mul_neg, eq_neg_iff_add_eq_zero]
    constructor <;> intro h <;> simpa only [add_assoc, add_comm, add_left_comm] using h
  rw [halg, hstep]
  constructor
  · intro h
    simpa only [mul_assoc, h₁, mul_one] using congrArg (· * (-A)) h
  · intro h
    rw [h, mul_assoc, h₂, mul_one]

/-- Every homogeneous interior balance equation holds for the geometric
candidate. P may in particular be a one-row vector. -/
theorem geometric_bulk_balance {J : Type*} (P : Matrix J I ℝ) (R A B D : Block I)
    (h : R^2 * D + R * A + B = 0) (n : ℕ) :
    (P * R^n) * B + (P * R^(n+1)) * A + (P * R^(n+2)) * D = 0 := by
  have h' : B + R*A + R*(R*D) = 0 := by
    simpa only [pow_two, mul_assoc, add_assoc, add_comm, add_left_comm] using h
  simpa only [Matrix.mul_add, pow_succ, Matrix.mul_assoc, Matrix.mul_zero] using
    congrArg ((P * R^n) * ·) h'

/-- Printed (7.3.19) starts at the identity. For M/M/1 with rates one and
two, this stays at one although the least nonnegative fixed point is one half. -/
theorem identity_start_counterexample :
    let f : ℝ → ℝ := fun r => (1 + 2*r^2)/3
    (∀ n : ℕ, f^[n] 1 = 1) ∧ f (1/2) = 1/2 ∧ (1/2 : ℝ) < 1 ∧
    ∀ r : ℝ, 0 ≤ r → f r = r → 1/2 ≤ r := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · intro n
    apply Function.IsFixedPt.iterate (x := (1 : ℝ))
    norm_num [Function.IsFixedPt]
  · intro r _ hr
    by_contra! h
    have hp : 0 < (1-r)*(1-2*r) := mul_pos (by linarith) (by linarith)
    nlinarith

end LeanQueueingTheory.Markov.QuasiBirthDeath
