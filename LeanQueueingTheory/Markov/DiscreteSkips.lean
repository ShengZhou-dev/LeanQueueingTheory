import LeanQueueingTheory.Markov.DiscreteConvolution

/-! # Eliminating zero-duration restarts in a discrete counting chain -/
namespace LeanQueueingTheory.Markov.DiscretePH
open Matrix Set
variable {J : Type*} [Fintype J] [DecidableEq J] (E : DiscretePH J)

noncomputable def skips (p : ℝ) := (1-p • E.step)⁻¹
noncomputable def restart (p : ℝ) := E.skips p * E.step

theorem atom_mem : E.atom ∈ Icc (0:ℝ) 1 :=
  ⟨E.atom_nonneg,sub_le_self _ (Finset.sum_nonneg (fun i _ => E.initial_nonneg i))⟩

theorem skips_nonneg {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (i j : J) : 0 ≤ E.skips p i j := by
  have h := Pi.hasSum.mp (Pi.hasSum.mp (E.series hp) i) j
  rw [skips,← h.tsum_eq]
  exact tsum_nonneg (fun n => Substochastic.power_nonneg (p • E.step)
    (fun k l => mul_nonneg hp.1 (E.nonneg k l)) n i j)

theorem restart_nonneg {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (i j : J) : 0 ≤ E.restart p i j :=
  Finset.sum_nonneg (fun l _ => mul_nonneg (E.skips_nonneg hp i l) (E.nonneg l j))

theorem skips_balance {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : E.skips p-p • E.restart p = 1 := by
  have h := nonsing_inv_mul (1-p • E.step) ((1-p • E.step).isUnit_iff_isUnit_det.mp (E.scaled_unit hp))
  simpa only [skips,restart,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul] using h

theorem skips_complement {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    1-(1-p) • E.restart p = E.skips p*(1-E.step) := by
  rw [Matrix.mul_sub,Matrix.mul_one,← E.skips_balance hp,sub_smul,one_smul]
  unfold restart; abel

theorem restart_unit {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : IsUnit (1-(1-p) • E.restart p) := by
  rw [E.skips_complement hp]
  exact (Matrix.isUnit_nonsing_inv_iff.mpr (E.scaled_unit hp)).mul E.proper

theorem restart_exit {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (j : J) :
    1-(1-p)*(∑ l, E.restart p j l) = (E.skips p *ᵥ E.exit) j := by
  rw [E.exit_eq,mulVec_mulVec,← E.skips_complement hp,sub_mulVec,one_mulVec,smul_mulVec]
  simp [mulVec,dotProduct]

theorem skips_atom {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (j : J) :
    1-(1-p)*(∑ l, E.skips p j l) = p*(E.skips p *ᵥ E.exit) j := by
  have k := congrArg (fun A : Matrix J J ℝ => A *ᵥ (fun _ => (1:ℝ))) (E.skips_balance hp)
  rw [sub_mulVec,smul_mulVec,one_mulVec] at k
  have h := congrFun k j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,mul_one] at h
  rw [← E.restart_exit hp]
  linear_combination -(1-p)*h

theorem skipped_equation {p f : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (y : J → ℝ)
    (hy : y = E.exit + f • (E.step *ᵥ y)) :
    y = E.skips p *ᵥ E.exit + (f-p) • (E.restart p *ᵥ y) := by
  have h := congrArg (fun v => E.skips p *ᵥ v) hy
  simp only [mulVec_add,mulVec_smul,mulVec_mulVec] at h
  have k := congrArg (fun A : Matrix J J ℝ => A *ᵥ y) (E.skips_balance hp)
  simp only [sub_mulVec,smul_mulVec,one_mulVec] at k
  calc
    y = _ := k.symm
    _ = _ := by rw [h,sub_smul]; unfold restart; abel

theorem skipped_pgf {p f : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (y : J → ℝ)
    (hy : y = E.exit + f • (E.step *ᵥ y)) :
    f • y = p • (E.skips p *ᵥ E.exit) + (f-p) • (E.skips p *ᵥ y) := by
  have eq := E.skipped_equation hp y hy
  have k := congrArg (fun A : Matrix J J ℝ => A *ᵥ y) (E.skips_balance hp)
  simp only [sub_mulVec,smul_mulVec,one_mulVec] at k
  ext j
  have e := congrFun eq j
  have b := congrFun k j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e b ⊢
  linear_combination p*e - (f-p)*b

end LeanQueueingTheory.Markov.DiscretePH
