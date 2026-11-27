import LeanQueueingTheory.Queue.BatchServiceBlocks
import LeanQueueingTheory.Queue.AdmissionFirstLaw
import LeanQueueingTheory.Queue.VacationOccupation
import LeanQueueingTheory.Markov.FiniteStationaryRow

/-! # Regularity of the full level and the level dependence of whole-batch kernels -/
namespace LeanQueueingTheory.Queue.BatchAdmission.Input
open Markov Markov.PhaseType Matrix NormedSpace
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ} (A : Input I K) (p : Policy)

theorem same_level_exp (t : ℝ) (n : Level K) (a b : I) :
    exp (t • (A.arrivalChain p).G) (n,a) (n,b) = exp (t • A.jump p n n) a b := by
  let G := (A.arrivalChain p).G
  have tri : G.BlockTriangular Prod.fst := by
    intro ⟨l,i⟩ ⟨m,j⟩ h
    exact congrFun (congrFun (A.lower p h) i) j
  have power (s : ℕ) (i j : I) : (G^s) (n,i) (n,j)=(A.jump p n n^s) i j := by
    induction s generalizing i j with
    | zero => simp [Matrix.one_apply]
    | succ s ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single n]
      · rw [Matrix.mul_apply]; simp only [ih]; rfl
      · intro l _ ne; apply Finset.sum_eq_zero; intro r _
        rcases lt_or_gt_of_ne ne with lt|gt
        · rw [(tri.pow s) (i := (n,i)) (j := (l,r)) lt,zero_mul]
        · change _*A.jump p l n r j=0; rw [A.lower p gt]; simp
      · simp
  have h := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) (t • G)) (n,a)) (n,b)
  have e := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) (t • A.jump p n n)) a) b
  apply h.unique; apply e.congr_fun; intro s
  simp only [smul_pow,Matrix.smul_apply,smul_eq_mul,power]

omit [DecidableEq I] in
theorem full_background : A.jump p (Fin.last K) (Fin.last K)=VacationBoundary.phaseGenerator A := by
  ext a b
  rw [←VacationBoundary.phase_jump A p (Fin.last K),Finset.sum_eq_single (Fin.last K)]
  · intro n _ ne; have h : n < Fin.last K := lt_of_le_of_ne (Fin.le_last _) ne
    rw [A.lower p h]; rfl
  · simp

theorem full_singular [Nonempty I] : ¬IsUnit (A.jump p (Fin.last K) (Fin.last K)) := by
  apply FiniteInvariant.conservative_singular; intro a
  have h := A.row p (Fin.last K) a
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (Fin.last K)] at h
  · exact h
  · intro n _ ne; change (∑ b, A.jump p (Fin.last K) n a b)=0
    rw [A.lower p (lt_of_le_of_ne (Fin.le_last _) ne)]; simp
  · simp

/-- One phase, capacity two, all arriving batches contain two customers. -/
noncomputable def pairs : Input Unit 2 where
  silent := -1
  batch k := if k=1 then 1 else 0
  off := by intro i j ne; exact (ne (Subsingleton.elim ..)).elim
  nonneg := by intro k i j; cases i; cases j; by_cases h : k=1 <;> simp [h]
  balanced := by intro i; cases i; simp [Fin.sum_univ_succ]

theorem pairs_blocks :
    pairs.jump .wholeBatch 0 0 = -1 ∧ pairs.jump .wholeBatch 1 1=0 ∧
      pairs.jump .partialBatch 1 2=1 ∧ pairs.jump .wholeBatch 1 2=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> cases i <;> cases j <;>
    norm_num [jump,pairs,target,Fin.sum_univ_succ] <;> simp (config := { decide := true })

/-- A proper first admission from empty coexists with a singular *interior*
diagonal. At the full level a positive transform parameter can be regular. -/
theorem regularity_counterexamples :
    IsUnit (pairs.jump .wholeBatch 0 0) ∧ ¬IsUnit (pairs.jump .wholeBatch 1 1) ∧
      IsUnit ((1:ℝ) • (1:Matrix Unit Unit ℝ)+pairs.jump .wholeBatch 2 2) := by
  rw [pairs_blocks.1,pairs_blocks.2.1,show (2:Level 2)=Fin.last 2 from rfl,full_background]
  have zero : VacationBoundary.phaseGenerator pairs=0 := by
    ext i j; cases i; cases j; norm_num [VacationBoundary.phaseGenerator,pairs,Fin.sum_univ_succ]; simp (config := {decide := true})
  simp [zero]

theorem unequal_starting_levels :
    (pairs.arrivalChain .wholeBatch).terminal (pointPeriod 1) (0,()) (0,()) = Real.exp (-1) ∧
    (pairs.arrivalChain .wholeBatch).terminal (pointPeriod 1) (1,()) (1,()) = 1 := by
  simp only [ConservativeGenerator.terminal_entry,pointPeriod,MeasureTheory.integral_dirac,one_smul,NNReal.coe_one]
  rw [show exp (pairs.arrivalChain .wholeBatch).G (0,()) (0,()) = exp (pairs.jump .wholeBatch 0 0) () () by
    simpa using pairs.same_level_exp .wholeBatch 1 0 () (),
    show exp (pairs.arrivalChain .wholeBatch).G (1,()) (1,()) = exp (pairs.jump .wholeBatch 1 1) () () by
    simpa using pairs.same_level_exp .wholeBatch 1 1 () (),pairs_blocks.1,pairs_blocks.2.1,exp_zero]
  have h := (algebraMap_exp_comm (𝔸 := Matrix Unit Unit ℝ) (-1:ℝ)).symm
  simp only [Algebra.algebraMap_eq_smul_one,neg_one_smul] at h
  simp [h,Real.exp_eq_exp_ℝ]

end LeanQueueingTheory.Queue.BatchAdmission.Input
