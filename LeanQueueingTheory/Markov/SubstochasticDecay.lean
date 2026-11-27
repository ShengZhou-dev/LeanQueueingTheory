import LeanQueueingTheory.Markov.TransientRouting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix

/-! # Geometric transience of finite substochastic matrices

Solve the Poisson equation with unit right-hand side. Adding a constant to
the solution preserves the drift inequality because every row sum is at most
one. The resulting positive weight gives a strict contraction, including
for reducible matrices and for phases with no direct access to the exterior.
-/
namespace LeanQueueingTheory.Markov.Substochastic
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)

omit [DecidableEq I] in
theorem monotone_action (hn : ∀ i j, 0 ≤ P i j) {x y : I → ℝ} (h : x ≤ y) : P *ᵥ x ≤ P *ᵥ y :=
  fun i => Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hn i j))

theorem weight (hr : ∀ i, ∑ j, P i j ≤ 1) (hu : IsUnit (1-P)) :
    ∃ (w : I → ℝ) (q : ℝ), 0 ≤ q ∧ q < 1 ∧ (∀ i, 1 ≤ w i) ∧
      ∀ i, (P *ᵥ w) i ≤ q*w i := by
  let u := (1-P)⁻¹ *ᵥ (fun _ : I => (1:ℝ))
  have hu' : (1-P) *ᵥ u = fun _ => 1 := by
    rw [show (1-P) *ᵥ u = ((1-P)*(1-P)⁻¹) *ᵥ (fun _ : I => (1:ℝ)) from mulVec_mulVec ..,
      mul_nonsing_inv _ ((1-P).isUnit_iff_isUnit_det.mp hu),one_mulVec]
  rw [sub_mulVec,one_mulVec] at hu'
  let C := 1 + ∑ j, |u j|
  let w := fun i => u i+C
  have Cpos : 0 ≤ C := by dsimp [C]; positivity
  have one (i : I) : 1 ≤ w i := by
    have bound := Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)
    dsimp [w,C]
    linarith [neg_abs_le (u i)]
  let B := 1 + ∑ i, w i
  have nn (i : I) : 0 ≤ w i := zero_le_one.trans (one i)
  have B1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => nn i))
  have Bpos : 0 < B := zero_lt_one.trans_le B1
  let q := 1-1/B
  refine ⟨w,q,sub_nonneg.mpr ((div_le_one Bpos).mpr B1),sub_lt_self _ (one_div_pos.mpr Bpos),one,?_⟩
  intro i
  have drift : (P *ᵥ w) i ≤ w i - 1 := by
    change ∑ j, P i j*(u j+C) ≤ u i+C-1
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    have eq := congrFun hu' i
    change u i - (∑ j, P i j*u j) = 1 at eq
    have le := mul_le_mul_of_nonneg_right (hr i) Cpos
    linarith
  apply drift.trans
  have le : w i ≤ B := (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  change w i-1 ≤ (1-1/B)*w i
  rw [sub_mul,one_mul,one_div,← div_eq_inv_mul]
  linarith [(div_le_one Bpos).mpr le]

theorem power_nonneg (hn : ∀ i j, 0 ≤ P i j) (n : ℕ) (i j : I) : 0 ≤ (P^n) i j := by
  induction n generalizing i j with
  | zero => simp [Matrix.one_apply]; positivity
  | succ n ih => exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (hn k j))

theorem power_bound (hn : ∀ i j, 0 ≤ P i j) (w : I → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ i, 1 ≤ w i) (contract : ∀ i, (P *ᵥ w) i ≤ q*w i) (n : ℕ) (i j : I) :
    (P^n) i j ≤ q^n*w i := by
  have weighted : (P^n) *ᵥ w ≤ q^n • w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',← mulVec_mulVec]
      apply (monotone_action P hn ih).trans
      rw [mulVec_smul]
      intro i
      change q^n*(P *ᵥ w) i ≤ q^(n+1)*w i
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (contract i) (pow_nonneg hq n)
  have term := Finset.single_le_sum (s := Finset.univ) (fun k _ =>
    mul_nonneg (power_nonneg P hn n i k) (zero_le_one.trans (hw k))) (Finset.mem_univ j)
  apply le_trans _ (term.trans (weighted i))
  exact le_mul_of_one_le_right (power_nonneg P hn n i j) (hw j)

theorem summable_powers (hn : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j ≤ 1) (hu : IsUnit (1-P)) :
    Summable (fun n : ℕ => P^n) := by
  obtain ⟨w,q,hq,hlt,hw,hcon⟩ := weight P hr hu
  apply Pi.summable.mpr
  intro i
  apply Pi.summable.mpr
  intro j
  apply Summable.of_nonneg_of_le (fun n => power_nonneg P hn n i j)
    (fun n => power_bound P hn w hq hw hcon n i j)
  exact (summable_geometric_of_lt_one hq hlt).mul_right _

end LeanQueueingTheory.Markov.Substochastic
