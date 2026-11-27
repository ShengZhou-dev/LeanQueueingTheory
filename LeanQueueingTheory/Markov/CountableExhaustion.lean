import LeanQueueingTheory.Markov.KilledExponential

/-! # The minimal transition semigroup of a countable conservative Q-matrix

Killing on exit from the first N states gives increasing transition
probabilities. Their limit retains precisely the probability of finite
trajectories. The limit can lose mass when jump rates grow without bound.
-/
namespace LeanQueueingTheory.Markov
open Matrix NormedSpace MeasureTheory
open scoped ENNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

structure CountableGenerator where
  Q : ℕ → ℕ → ℝ
  off : ∀ i j,i≠j → 0≤Q i j
  row : ∀ i, HasSum (Q i) 0

namespace CountableGenerator
variable (C : CountableGenerator)
def box (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => C.Q i j

theorem box_off (n : ℕ) (i j : Fin n) (h : i≠j) : 0≤C.box n i j :=
  C.off _ _ (fun he => h (Fin.ext he))

theorem box_rows (n : ℕ) (i : Fin n) : ∑ j,C.box n i j ≤ 0 := by
  rw [show (∑ j,C.box n i j) = ∑ j ∈ Finset.range n,C.Q i j from Fin.sum_univ_eq_sum_range (C.Q i) n]
  apply sum_le_hasSum _ _ (C.row i)
  intro j hj; exact C.off _ _ (fun e => hj (Finset.mem_range.mpr (e ▸ i.isLt)))

noncomputable def finite (n : ℕ) (t : ℝ) := exp (t • C.box n)
theorem finite_sub (n : ℕ) {t : ℝ} (ht : 0≤t) (i : Fin n) :
    (∀ j,0≤C.finite n t i j) ∧ ∑ j,C.finite n t i j≤1 :=
  KilledExponential.substochastic _ (C.box_off n) (C.box_rows n) ht i

noncomputable def killedEntry (n : ℕ) (t : ℝ) (i j : ℕ) : ℝ≥0∞ :=
  if hi : i<n then if hj : j<n then ENNReal.ofReal (C.finite n t ⟨i,hi⟩ ⟨j,hj⟩) else 0 else 0

theorem increasing {t : ℝ} (ht : 0≤t) (i j : ℕ) : Monotone (fun n => C.killedEntry n t i j) := by
  apply monotone_nat_of_le_succ; intro n
  by_cases hi : i<n <;> by_cases hj : j<n
  · simp only [killedEntry,dif_pos hi,dif_pos hj,dif_pos (Nat.lt_succ_of_lt hi),dif_pos (Nat.lt_succ_of_lt hj)]
    exact ENNReal.ofReal_le_ofReal (KilledExponential.principal_le (C.box (n+1)) (C.box_off _) ht ⟨i,hi⟩ ⟨j,hj⟩)
  all_goals simp [killedEntry,hi,hj]

theorem tsum_fin (n : ℕ) (f : Fin n → ℝ≥0∞) :
    (∑' k : ℕ, if h : k<n then f ⟨k,h⟩ else 0)=∑ k,f k := by
  rw [tsum_eq_sum (s := Finset.range n) (fun k hk => dif_neg (fun e => hk (Finset.mem_range.mpr e))),
    ←Fin.sum_univ_eq_sum_range]
  simp

theorem killed_row (n : ℕ) {t : ℝ} (ht : 0≤t) (i : ℕ) : ∑' j,C.killedEntry n t i j ≤ 1 := by
  by_cases hi : i<n
  · simp only [killedEntry,dif_pos hi]
    rw [tsum_fin n (fun j => ENNReal.ofReal (C.finite n t ⟨i,hi⟩ j)),←ENNReal.ofReal_sum_of_nonneg (fun j _ => (C.finite_sub n ht ⟨i,hi⟩).1 j)]
    exact ENNReal.ofReal_le_one.mpr ((C.finite_sub n ht ⟨i,hi⟩).2)
  · simp [killedEntry,hi]

theorem killed_add (n : ℕ) {s t : ℝ} (hs : 0≤s) (ht : 0≤t) (i j : ℕ) :
    C.killedEntry n (s+t) i j = ∑' k,C.killedEntry n s i k * C.killedEntry n t k j := by
  by_cases hi : i<n <;> by_cases hj : j<n
  · let a : Fin n := ⟨i,hi⟩; let b : Fin n := ⟨j,hj⟩
    have E : C.finite n (s+t) = C.finite n s * C.finite n t := by
      rw [finite,add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)]; rfl
    rw [killedEntry,dif_pos hi,dif_pos hj,E,Matrix.mul_apply,ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg ((C.finite_sub n hs a).1 k) ((C.finite_sub n ht k).1 b))]
    simp_rw [ENNReal.ofReal_mul ((C.finite_sub n hs a).1 _)]
    rw [←tsum_fin]
    apply tsum_congr; intro k
    by_cases hk : k<n <;> simp [killedEntry,hi,hj,hk,a,b]
  all_goals simp [killedEntry,hi,hj,apply_dite]

noncomputable def entry (t : ℝ) (i j : ℕ) := ⨆ n,C.killedEntry n t i j

private theorem tsum_sup (f : ℕ → ℕ → ℝ≥0∞) (mon : Monotone f) :
    (∑' j, ⨆ n,f n j)=⨆ n,∑' j,f n j := by
  simp_rw [←lintegral_count]
  exact lintegral_iSup (fun _ => Measurable.of_discrete) mon

theorem row_le {t : ℝ} (ht : 0≤t) (i : ℕ) : ∑' j,C.entry t i j≤1 := by
  rw [show (∑' j,C.entry t i j)=_ from tsum_sup (fun n j => C.killedEntry n t i j) (fun _ _ h j => C.increasing ht i j h)]
  exact iSup_le fun n => C.killed_row n ht i

theorem compose {s t : ℝ} (hs : 0≤s) (ht : 0≤t) (i j : ℕ) :
    C.entry (s+t) i j = ∑' k,C.entry s i k*C.entry t k j := by
  have mono (k : ℕ) : Monotone (fun n => C.killedEntry n s i k*C.killedEntry n t k j) :=
    (C.increasing hs i k).mul' (C.increasing ht k j)
  have diag (k : ℕ) : C.entry s i k*C.entry t k j = ⨆ n,C.killedEntry n s i k*C.killedEntry n t k j := by
    rw [entry,entry,ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    apply le_antisymm
    · apply iSup_le; intro a; apply iSup_le; intro b
      exact (mul_le_mul' (C.increasing hs i k (le_max_left a b)) (C.increasing ht k j (le_max_right a b))).trans
        (le_iSup (fun n => C.killedEntry n s i k*C.killedEntry n t k j) (max a b))
    · apply iSup_le; intro n
      exact le_iSup_of_le n (le_iSup (fun b => C.killedEntry n s i k*C.killedEntry b t k j) n)
  simp_rw [diag]
  rw [tsum_sup _ (fun _ _ h k => mono k h)]
  exact iSup_congr (fun n => C.killed_add n hs ht i j)

theorem identity (i j : ℕ) : C.entry 0 i j = if i=j then 1 else 0 := by
  by_cases eq : i=j
  · subst j; simp only [if_true]
    refine le_antisymm ((ENNReal.le_tsum i).trans (C.row_le le_rfl i)) ?_
    exact (show 1≤C.killedEntry (i+1) 0 i i by simp [killedEntry,finite]).trans (le_iSup (fun n => C.killedEntry n 0 i i) (i+1))
  · rw [if_neg eq]; apply le_antisymm _ (bot_le)
    apply iSup_le; intro n; simp [killedEntry,finite,Fin.ext_iff,eq]

end CountableGenerator
end LeanQueueingTheory.Markov
