import LeanQueueingTheory.Queue.PathModes
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Orthogonality and normalization of all finite-queue modes -/
namespace LeanQueueingTheory.Queue.PathModes
open Matrix Real Finset
open scoped Matrix
variable {n : ℕ}

noncomputable def stiffness (q : ℝ) := (incidence (n := n) q)ᵀ * incidence q
noncomputable def column (q : ℝ) : Fin (n+1) → Fin (n+1) → ℝ :=
  Fin.cases (fun r => q^r.val) (fun m r => mode q (angle m) r.val)
noncomputable def energy (q : ℝ) : Fin (n+1) → ℝ := Fin.cases 0 (fun m => frequency q (angle m))
noncomputable def mass (q : ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (∑ r : Fin (n+1), (q^r.val)^2) (fun m => frequency q (angle m)*((n:ℝ)+1)/2)

theorem eigen (q : ℝ) (m : Fin (n+1)) :
    stiffness q *ᵥ column q m = energy q m • column q m := by
  refine Fin.cases ?_ (fun j => ?_) m
  · simp [column, energy, stiffness, ←mulVec_mulVec, difference_ground]
  · simp only [column, energy, Fin.cases_succ,stiffness,←mulVec_mulVec,difference_mode]
    change _ *ᵥ (frequency q (angle j) • _) = _
    rw [mulVec_smul,transpose_wave]

theorem frequency_pos {q : ℝ} (hq : 0 < q) (m : Fin n) : 0 < frequency q (angle m) := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (angle_lt_pi m).le (angle_pos m)
  rw [cos_zero] at hc
  unfold frequency
  nlinarith [sq_nonneg (q-1),mul_pos hq (sub_pos.mpr hc)]

theorem energy_injective {q : ℝ} (hq : 0 < q) : Function.Injective (@energy n q) := by
  have mono : StrictMono fun m : Fin n => frequency q (angle m) := by
    intro i j hij
    have hc := cos_lt_cos_of_nonneg_of_le_pi (angle_pos i).le (angle_lt_pi j).le (angle_strict hij)
    unfold frequency
    nlinarith [mul_pos hq (sub_pos.mpr hc)]
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
  · simp
  · simp [energy, (frequency_pos hq _).ne]
  · simp [energy, (frequency_pos hq _).ne']
  · simpa [energy] using fun h => mono.injective h

theorem mass_pos {q : ℝ} (hq : 0 < q) (m : Fin (n+1)) : 0 < mass q m := by
  refine Fin.cases ?_ (fun j => ?_) m
  · change 0 < ∑ r : Fin (n+1), (q^r.val)^2
    exact Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty
  · change 0 < frequency q (angle j)*((n:ℝ)+1)/2
    exact div_pos (mul_pos (frequency_pos hq j) (by positivity)) (by norm_num)

theorem column_norm (q : ℝ) (m : Fin (n+1)) :
    column q m ⬝ᵥ column q m = mass q m := by
  refine Fin.cases ?_ (fun j => ?_) m
  · simp [column,mass,dotProduct,sq]
  · simp only [column,Fin.cases_succ,mass]
    conv_lhs => rhs; rw [← transpose_wave q j]
    rw [dotProduct_transpose_mulVec,difference_mode,dotProduct]
    calc
      _ = frequency q (angle j) * ∑ i : Fin n, wave (angle j) (i.val+1)^2 := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [dirichlet_norm]; ring

theorem orthogonal {q : ℝ} (hq : 0 < q) {i j : Fin (n+1)} (h : i ≠ j) :
    column q i ⬝ᵥ column q j = 0 := by
  let H := stiffness (n := n) q
  have hs : Hᵀ = H := by simp [H,stiffness,transpose_mul]
  have hh := dotProduct_transpose_mulVec H (column q i) (column q j)
  rw [hs] at hh
  change _ ⬝ᵥ stiffness q *ᵥ _ = _ ⬝ᵥ stiffness q *ᵥ _ at hh
  rw [eigen,eigen,dotProduct_smul,dotProduct_smul,dotProduct_comm (column q j)] at hh
  exact (mul_eq_zero.mp (show (energy q j-energy q i)*(column q i ⬝ᵥ column q j)=0 by
    simp only [smul_eq_mul] at hh; linarith)).resolve_left
    (sub_ne_zero.mpr ((energy_injective hq).ne h.symm))

end LeanQueueingTheory.Queue.PathModes
