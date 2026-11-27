import LeanQueueingTheory.Queue.Priority
import Mathlib.Data.List.Sort

/-! # The cost/load rule for strict nonpreemptive priority

Write r for the capacity left by higher-priority classes. The class mean
in Priority.class_wait is R/(r*(r-load)). Adjacent exchange and insertion
sort yield a global minimum over all permutations, with ties allowed.
-/
namespace LeanQueueingTheory.Queue.Priority
variable {ι : Type*}

noncomputable def scheduleCost (ρ C : ι → ℝ) (R r : ℝ) : List ι → ℝ
  | [] => 0
  | i :: rest => C i * (R / (r*(r-ρ i))) + scheduleCost ρ C R (r-ρ i) rest

private theorem exchange {ρ C : ι → ℝ} {R r : ℝ} (i j : ι) (rest : List ι)
    (hi : 0 < ρ i) (hj : 0 < ρ j) (hR : 0 ≤ R) (hsp : ρ i+ρ j < r)
    (hratio : C j / ρ j ≤ C i / ρ i) :
    scheduleCost ρ C R r (i::j::rest) ≤ scheduleCost ρ C R r (j::i::rest) := by
  have hd : r-(ρ j)-ρ i = r-(ρ i)-ρ j := by ring
  simp only [scheduleCost,hd]
  have hp : C j * ρ i ≤ C i * ρ j := (div_le_div_iff₀ hj hi).mp hratio
  have hfactor : 0 ≤ R * (2*r-ρ i-ρ j) * (C i*ρ j-C j*ρ i) :=
    mul_nonneg (mul_nonneg hR (by linarith)) (sub_nonneg.mpr hp)
  have h₀ : 0 < r := by linarith
  have h₁ : 0 < r-ρ i := by linarith
  have h₂ : 0 < r-ρ j := by linarith
  have h₃ : 0 < r-ρ i-ρ j := by linarith
  rw [←sub_nonneg]
  have he :
      C j*(R/(r*(r-ρ j))) + (C i*(R/((r-ρ j)*(r-ρ i-ρ j))) + scheduleCost ρ C R (r-ρ i-ρ j) rest) -
      (C i*(R/(r*(r-ρ i))) + (C j*(R/((r-ρ i)*(r-ρ i-ρ j))) + scheduleCost ρ C R (r-ρ i-ρ j) rest)) =
      R*(2*r-ρ i-ρ j)*(C i*ρ j-C j*ρ i)/(r*(r-ρ i)*(r-ρ j)*(r-ρ i-ρ j)) := by
    field_simp
    ring
  rw [he]
  exact div_nonneg hfactor (by positivity)

variable [LinearOrder ι]

private theorem insert_improves {ρ C : ι → ℝ} {R : ℝ} (hρ : ∀ i, 0 < ρ i)
    (hR : 0 ≤ R) (horder : Antitone (fun i => C i / ρ i)) (i : ι) (l : List ι)
    (r : ℝ) (hs : ρ i+(l.map ρ).sum < r) :
    scheduleCost ρ C R r (l.orderedInsert (· ≤ ·) i) ≤ scheduleCost ρ C R r (i::l) := by
  induction l generalizing r with
  | nil => rfl
  | cons j l ih =>
    by_cases hij : i ≤ j
    · rw [List.orderedInsert_cons_of_le (· ≤ ·) l hij]
    · rw [List.orderedInsert_of_not_le (· ≤ ·) l hij]
      have hsum : 0 ≤ (l.map ρ).sum := List.sum_nonneg fun x hx => by
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
        exact (hρ y).le
      simp only [List.map_cons,List.sum_cons] at hs
      apply le_trans _ (exchange j i l (hρ j) (hρ i) hR (by linarith) (horder (le_of_not_ge hij)))
      exact add_le_add_right (ih (r-ρ j) (by linarith)) _

/-- Class labels may be chosen in any descending order of C/ρ. A sorted
schedule minimizes the sum of class costs times their class mean waits. -/
theorem ratio_order_optimal {ρ C : ι → ℝ} {R : ℝ} (hρ : ∀ i, 0 < ρ i)
    (hR : 0 ≤ R) (horder : Antitone (fun i => C i / ρ i))
    (best any : List ι) (hp : best.Perm any) (hb : best.Pairwise (· ≤ ·))
    (r : ℝ) (hs : (any.map ρ).sum < r) :
    scheduleCost ρ C R r best ≤ scheduleCost ρ C R r any := by
  have sorted (l : List ι) (z : ℝ) (hz : (l.map ρ).sum < z) :
      scheduleCost ρ C R z (l.insertionSort (· ≤ ·)) ≤ scheduleCost ρ C R z l := by
    induction l generalizing z with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons] at hz
      rw [List.insertionSort_cons]
      have he := ((List.perm_insertionSort (· ≤ ·) l).map ρ).sum_eq
      apply (insert_improves hρ hR horder i _ z (by rwa [he])).trans
      exact add_le_add_right (ih (z-ρ i) (by linarith)) _
  have he := (hp.trans (List.perm_insertionSort (· ≤ ·) any).symm).eq_of_pairwise'
    hb (List.pairwise_insertionSort (· ≤ ·) any)
  rw [he]
  exact sorted any r hs

end LeanQueueingTheory.Queue.Priority
