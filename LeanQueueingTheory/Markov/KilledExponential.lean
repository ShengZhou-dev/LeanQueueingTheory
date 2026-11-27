import LeanQueueingTheory.Markov.RandomPeriod

/-! # Finite killed transition probabilities and monotonicity under exhaustion -/
namespace LeanQueueingTheory.Markov.KilledExponential
open Matrix NormedSpace PhaseType
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem power_rows (P : Matrix I I ℝ) (hn : ∀ i j,0≤P i j) (hr : ∀ i, ∑ j,P i j≤1)
    (n : ℕ) (i : I) : ∑ j,(P^n) i j≤1 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ']; simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun j _ => by
      rw [←Finset.mul_sum]; exact mul_le_of_le_one_right (hn i j) (ih j))).trans (hr i)

theorem substochastic (G : Matrix I I ℝ) (off : ∀ i j,i≠j → 0≤G i j)
    (row : ∀ i, ∑ j,G i j≤0) {t : ℝ} (ht : 0≤t) (i : I) :
    (∀ j,0≤exp (t • G) i j) ∧ ∑ j,exp (t • G) i j≤1 := by
  let P := killed G
  let u := t*clock G
  have hu : 0≤u := mul_nonneg ht (clock_pos G).le
  have s (j : I) := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) (u • P)) i) j
  simp only [smul_pow,Matrix.smul_apply,smul_eq_mul] at s
  have positive (n : ℕ) (j : I) := Substochastic.power_nonneg P (killed_nonneg G off) n i j
  have comparison : ∑ j,exp (u • P) i j ≤ Real.exp u := by
    have h := hasSum_sum (s := Finset.univ) (fun j _ => s j)
    have e := exp_series_hasSum_exp' (𝕂 := ℝ) u
    rw [Real.exp_eq_exp_ℝ]
    apply hasSum_le _ h e
    intro n
    simp only [←Finset.mul_sum,smul_eq_mul]
    have hrow := power_rows P (killed_nonneg G off) (killed_row G row) n i
    gcongr; exact mul_le_of_le_one_right (pow_nonneg hu n) hrow
  rw [poisson_expansion]
  change (∀ j,0≤Real.exp (-u)*exp (u • P) i j) ∧ (∑ j,Real.exp (-u)*exp (u • P) i j)≤1
  refine ⟨fun j => mul_nonneg (Real.exp_pos _).le ((s j).nonneg fun n => by positivity [positive n j]),?_⟩
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left comparison (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero])

private theorem shift_exp (G : Matrix I I ℝ) (c : ℝ) :
    exp G = Real.exp (-c) • exp (c • (1:Matrix I I ℝ)+G) := by
  have sc : exp (c • (1:Matrix I I ℝ)) = Real.exp c • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ] using
      (algebraMap_exp_comm (𝔸 := Matrix I I ℝ) c).symm
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left G).smul_left _),sc,smul_mul_assoc,one_mul,
    smul_smul,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

variable {n : ℕ}

private theorem sub_power (P : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hn : ∀ i j,0≤P i j)
    (k : ℕ) (i j : Fin n) :
    ((P.submatrix Fin.castSucc Fin.castSucc)^k) i j ≤ (P^k) i.castSucc j.castSucc := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_castSucc]
    apply le_add_of_le_of_nonneg
    · exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ih i l) (hn _ _)
    · exact mul_nonneg (Substochastic.power_nonneg P hn _ _ _) (hn _ _)

theorem principal_le (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (off : ∀ i j,i≠j → 0≤G i j)
    {t : ℝ} (ht : 0≤t) (i j : Fin n) :
    exp (t • G.submatrix Fin.castSucc Fin.castSucc) i j ≤ exp (t • G) i.castSucc j.castSucc := by
  let c := t*clock G
  let P := c • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)+t • G
  have hP : P=(t*clock G) • killed G := by
    simp only [P,c,killed,smul_add,smul_smul,mul_assoc,mul_inv_cancel₀ (clock_pos G).ne',mul_one]
  have hn (a b) : 0≤P a b := by rw [hP]; exact mul_nonneg (mul_nonneg ht (clock_pos G).le) (killed_nonneg G off a b)
  have res : P.submatrix Fin.castSucc Fin.castSucc =
      c • (1:Matrix (Fin n) (Fin n) ℝ)+t • G.submatrix Fin.castSucc Fin.castSucc := by
    ext a b; simp [P,Matrix.submatrix_apply,Matrix.one_apply]
  rw [shift_exp (t • G.submatrix Fin.castSucc Fin.castSucc) c,shift_exp (t • G) c,←res]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have L := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) (P.submatrix Fin.castSucc Fin.castSucc)) i) j
  have R := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) P) i.castSucc) j.castSucc
  exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (sub_power P hn k i j) (by positivity)) L R

end LeanQueueingTheory.Markov.KilledExponential
