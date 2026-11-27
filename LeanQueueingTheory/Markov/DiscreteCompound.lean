import LeanQueueingTheory.Markov.DiscreteSkips
import LeanQueueingTheory.Markov.PhaseRestartBlock
import LeanQueueingTheory.Probability.RandomCountSum

/-! # A discrete PH number of independent discrete PH durations (Theorem 7.7)

A duration absorbed at zero advances the counting chain without consuming
a step. Summing any number of these transitions gives the resolvent in
the initial row and restart block. The initial severity row already has
mass one minus the atom at zero.
-/
namespace LeanQueueingTheory.Markov.DiscretePH
open Matrix MeasureTheory ProbabilityTheory Set PhaseType.RandomSum
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (D : DiscretePH I) (E : DiscretePH J)

private theorem total_initial : ∑ i, D.initial i = 1-D.atom := by unfold atom; ring

noncomputable def compoundRow := E.initial ᵥ* E.skips D.atom

theorem compoundRow_nonneg (j : J) : 0 ≤ D.compoundRow E j :=
  Finset.sum_nonneg (fun l _ => mul_nonneg (E.initial_nonneg l) (E.skips_nonneg D.atom_mem l j))

theorem start_complement :
    1 - (∑ i, D.initial i)*(∑ l, D.compoundRow E l) =
      E.atom + D.atom*(E.initial ⬝ᵥ (E.skips D.atom *ᵥ E.exit)) := by
  have id (j : J) := E.skips_atom D.atom_mem j
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => congrArg (E.initial j * ·) (id j))
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at h
  rw [D.total_initial]
  have eq : (∑ l, D.compoundRow E l) = ∑ j, E.initial j*(∑ l, E.skips D.atom j l) := by
    simp only [compoundRow,vecMul,dotProduct,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [eq,Finset.mul_sum]
  unfold atom
  change 1-(∑ j, (1-D.atom)*(E.initial j*∑ l, E.skips D.atom j l)) =
    (1-∑ j, E.initial j)+D.atom*(∑ j, E.initial j*(E.skips D.atom *ᵥ E.exit) j)
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (1-D.atom),mul_left_comm D.atom]
  linarith only [h]

theorem compound_row_exit (i : I) (j : J) :
    1 - ∑ k, block D.step D.exit D.initial (E.restart D.atom) (i,j) k =
      D.exit i * (E.skips D.atom *ᵥ E.exit) j := by
  rw [block_row,D.total_initial,← E.restart_exit D.atom_mem]
  unfold exit; ring

noncomputable def compound : DiscretePH (I × J) where
  initial ij := D.initial ij.1 * D.compoundRow E ij.2
  initial_nonneg ij := mul_nonneg (D.initial_nonneg _) (D.compoundRow_nonneg E _)
  subprob := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    have nn : 0 ≤ E.initial ⬝ᵥ (E.skips D.atom *ᵥ E.exit) := Finset.sum_nonneg (fun j _ =>
      mul_nonneg (E.initial_nonneg j) (Finset.sum_nonneg (fun k _ => mul_nonneg (E.skips_nonneg D.atom_mem j k) (E.exit_nonneg k))))
    linarith [D.start_complement E, E.atom_nonneg, mul_nonneg D.atom_nonneg nn]
  step := block D.step D.exit D.initial (E.restart D.atom)
  nonneg ij kl := add_nonneg (ite_nonneg (D.nonneg _ _) le_rfl)
    (mul_nonneg (mul_nonneg (D.exit_nonneg _) (D.initial_nonneg _)) (E.restart_nonneg D.atom_mem _ _))
  row_le := by
    rintro ⟨i,j⟩
    apply sub_nonneg.mp
    rw [D.compound_row_exit]
    exact mul_nonneg (D.exit_nonneg _) (Finset.sum_nonneg (fun l _ =>
      mul_nonneg (E.skips_nonneg D.atom_mem j l) (E.exit_nonneg l)))
  proper := by
    simpa only [one_smul] using block_unit 1 D.step D.exit D.initial (E.restart D.atom)
      (by simpa using D.proper) (by simpa using D.exit_eq.symm)
      (by rw [D.total_initial]; exact E.restart_unit D.atom_mem)

theorem compound_atom : (D.compound E).atom = E.atom + D.atom*(E.initial ⬝ᵥ (E.skips D.atom *ᵥ E.exit)) := by
  change 1-∑ ij : I×J, D.initial ij.1 * D.compoundRow E ij.2 = _
  rw [Fintype.sum_prod_type]
  simpa only [← Finset.mul_sum,← Finset.sum_mul] using D.start_complement E

theorem pgf_mem {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : (∫ k, z^k ∂D.pmf.toMeasure) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun k => pow_nonneg hz.1 k),?_⟩
  calc
    _ ≤ ∫ _ : ℕ, (1:ℝ) ∂D.pmf.toMeasure := integral_mono_of_nonneg (ae_of_all _ fun k => pow_nonneg hz.1 k) (integrable_const _) (ae_of_all _ fun k => pow_le_one₀ hz.1 hz.2)
    _ = _ := by simp

theorem compound_pgf {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (∫ k, z^k ∂(D.compound E).pmf.toMeasure) = ∫ n, (∫ k, z^k ∂D.pmf.toMeasure)^n ∂E.pmf.toMeasure := by
  let f := ∫ k, z^k ∂D.pmf.toMeasure
  let x := D.continuation z
  let y := E.continuation f
  have hf := D.pgf_mem hz
  have fe : f = D.atom+z*(D.initial ⬝ᵥ x) := D.pgf hz
  have hy : y = E.exit + f • (E.step *ᵥ y) := funext (E.continuation_eq hf)
  let v := fun p : I×J => x p.1*y p.2
  have hv : v = (D.compound E).continuation z := by
    apply unique_continuation _ hz
    rintro ⟨i,j⟩
    change x i*y j = (1-∑ k, block D.step D.exit D.initial (E.restart D.atom) (i,j) k) +
      z*∑ q, block D.step D.exit D.initial (E.restart D.atom) (i,j) q*(x q.1*y q.2)
    rw [D.compound_row_exit,product_action]
    have ey := congrFun (E.skipped_equation D.atom_mem y hy) j
    change y j = _ + (f-D.atom)*(∑ l, E.restart D.atom j l*y l) at ey
    rw [fe,add_sub_cancel_left] at ey
    have ex := D.continuation_eq hz i
    change x i = D.exit i + z*(∑ k, D.step i k*x k) at ex
    unfold dotProduct at ey
    linear_combination y j*ex + D.exit i*ey
  change _ = ∫ n, f^n ∂E.pmf.toMeasure
  rw [(D.compound E).pgf hz,E.pgf hf,D.compound_atom,← hv]
  have dot : (D.compound E).initial ⬝ᵥ v = (D.initial ⬝ᵥ x) * (D.compoundRow E ⬝ᵥ y) := by
    change (∑ p : I×J, D.initial p.1 * D.compoundRow E p.2 * (x p.1*y p.2)) = _
    simp only [dotProduct,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [dot,compoundRow,← dotProduct_mulVec]
  have eq := congrArg (fun v => E.initial ⬝ᵥ v) (E.skipped_pgf D.atom_mem y hy)
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at eq
  change _ = E.atom+f*(E.initial ⬝ᵥ y)
  rw [fe,add_sub_cancel_left] at eq
  rw [fe]
  linear_combination -eq

theorem compound_law : Probability.RandomCountSum.sums D.pmf.toMeasure ∘ₘ E.pmf.toMeasure =
    (D.compound E).pmf.toMeasure := by
  apply Probability.pgf_ext
  intro z hz
  rw [Probability.RandomCountSum.count_pgf _ _ hz,D.compound_pgf E hz]

end LeanQueueingTheory.Markov.DiscretePH
