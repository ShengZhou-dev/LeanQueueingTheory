import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Detailed balance, reversed paths and Kolmogorov's cycle criterion
For a stationary Markov chain the mass of a finite path is its initial mass
times its transition product. Zero transitions are permitted in either direction.
-/
namespace LeanQueueingTheory.Markov.Reversibility
variable {E : Type*}

/-- A finite list of transitions with specified first and last state. -/
inductive Walk (E : Type*) : E → E → Type _
  | nil (i : E) : Walk E i i
  | step {i j k : E} (tail : Walk E j k) : Walk E i k

namespace Walk
variable {i j k : E}

def edge (i j : E) : Walk E i j := .step (.nil j)

def append : {i j k : E} → Walk E i j → Walk E j k → Walk E i k
  | _,_,_, .nil _, q => q
  | _,_,_, .step p, q => .step (p.append q)

def reverse : {i j : E} → Walk E i j → Walk E j i
  | _,_, .nil i => .nil i
  | i,_, @step _ _ j _ p => p.reverse.append (edge j i)

def flow (q : E → E → ℝ) : {i j : E} → Walk E i j → ℝ
  | _,_, .nil _ => 1
  | i,_, @step _ _ j _ p => q i j * p.flow q

theorem flow_append (q : E → E → ℝ) (u : Walk E i j) (v : Walk E j k) :
    (u.append v).flow q = u.flow q * v.flow q := by
  induction u with
  | nil => simp [append,flow]
  | step u ih => simp [append,flow,ih,mul_assoc]

theorem flow_reverse (q : E → E → ℝ) (u : Walk E i j) :
    u.reverse.flow q = u.flow (fun x y => q y x) := by
  induction u with
  | nil => rfl
  | step u ih => simp [reverse,flow_append,flow,edge,ih,mul_comm]

theorem flow_nonneg {q : E → E → ℝ} (hq : ∀ i j, 0 ≤ q i j) (u : Walk E i j) :
    0 ≤ u.flow q := by
  induction u with
  | nil => exact zero_le_one
  | step u ih => exact mul_nonneg (hq _ _) ih

end Walk

def Detailed (q : E → E → ℝ) (π : E → ℝ) := ∀ i j, π i * q i j = π j * q j i

def PathSymmetry (q : E → E → ℝ) (π : E → ℝ) :=
  ∀ {i j} (u : Walk E i j), π i * u.flow q = π j * u.reverse.flow q

def CycleCondition (q : E → E → ℝ) :=
  ∀ {i} (u : Walk E i i), u.flow q = u.reverse.flow q

def Communicates (q : E → E → ℝ) :=
  ∀ i j, ∃ u : Walk E i j, 0 < u.flow q

theorem path_iff_detailed (q : E → E → ℝ) (π : E → ℝ) :
    PathSymmetry q π ↔ Detailed q π := by
  constructor
  · intro h i j
    simpa [Walk.flow_reverse,Walk.edge,Walk.flow] using h (Walk.edge i j)
  · intro h i j u
    rw [Walk.flow_reverse]
    induction u with
    | nil => rfl
    | @step i j k u ih =>
      change π i * (q i j * u.flow q) = π k * (q j i * u.flow (fun x y => q y x))
      calc
        _ = (π i*q i j)*u.flow q := by ring
        _ = q j i * (π j*u.flow q) := by rw [h i j]; ring
        _ = _ := by rw [ih]; ring

theorem detailed_cycle {q : E → E → ℝ} {π : E → ℝ} (hπ : ∀ i, 0 < π i)
    (h : Detailed q π) : CycleCondition q := by
  intro i u
  exact mul_left_cancel₀ (hπ i).ne' ((path_iff_detailed q π).mpr h u)

/-- A connected transition graph admits a strictly positive detailed-balance
weight exactly when all finite cycle products agree with their reversals. -/
theorem cycle_iff_positive_weight (q : E → E → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (o : E) (hirr : Communicates q) : CycleCondition q ↔ ∃ π, (∀ i, 0 < π i) ∧ Detailed q π := by
  classical
  constructor
  · intro hc
    let u (i : E) := (hirr o i).choose
    have hf (i : E) : 0 < (u i).flow q := (hirr o i).choose_spec
    let rev := fun x y => q y x
    have hb (i : E) : 0 < (u i).flow rev := by
      obtain ⟨v,hv⟩ := hirr i o
      have h := hc ((u i).append v)
      rw [Walk.flow_reverse, Walk.flow_append, Walk.flow_append] at h
      have hp := h ▸ mul_pos (hf i) hv
      exact pos_of_mul_pos_left hp (v.flow_nonneg fun j k => hq k j)
    refine ⟨fun i => (u i).flow q / (u i).flow rev, fun i => div_pos (hf i) (hb i), ?_⟩
    intro i j
    have h := hc (((u i).append (Walk.edge i j)).append (u j).reverse)
    simp only [Walk.flow_reverse, Walk.flow_append, Walk.edge, Walk.flow, mul_one] at h
    field_simp [(hb i).ne',(hb j).ne']
    dsimp [rev]
    linear_combination h
  · rintro ⟨π,hp,h⟩
    exact detailed_cycle hp h

/-- Finite connected chains have a normalized reversible law whenever the
cycle test holds. -/
theorem finite_cycle_criterion [Fintype E] (q : E → E → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (o : E) (hirr : Communicates q) : CycleCondition q ↔
    ∃ π : E → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i) = 1 ∧ PathSymmetry q π := by
  constructor
  · intro h
    obtain ⟨w,hw,hd⟩ := (cycle_iff_positive_weight q hq o hirr).mp h
    have hsum : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) ⟨o,Finset.mem_univ _⟩
    refine ⟨fun i => w i / ∑ j, w j, fun i => div_pos (hw i) hsum, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hsum.ne']
    · apply (path_iff_detailed q (fun i => w i / ∑ j, w j)).mpr
      intro i j
      simpa only [div_mul_eq_mul_div] using congrArg (· / ∑ l, w l) (hd i j)
  · rintro ⟨w,hw,_,hs⟩
    exact detailed_cycle hw ((path_iff_detailed q w).mp hs)

end LeanQueueingTheory.Markov.Reversibility
