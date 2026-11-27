import LeanQueueingTheory.Queue.BatchPhaseChain
import LeanQueueingTheory.Markov.RandomPeriod
import LeanQueueingTheory.Markov.PhasePoissonCount

/-! # The first admitted batch during shutdown or standby

Freeze the positive levels on entry, so their phase records the admission
itself. A rejected oversized batch may change the phase at level zero.
-/
namespace LeanQueueingTheory.Queue.BatchAdmission.Input
open Matrix Markov Markov.PhaseType MeasureTheory NormedSpace
open scoped NNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ} (A : Input I K) (p : Policy)

noncomputable def stop : ConservativeGenerator (Level K × I) where
  G x y := if x.1=0 then A.jump p x.1 y.1 x.2 y.2 else 0
  off := by intro x y ne; split <;> first | exact A.jump_nonneg p ne | rfl
  balanced := by intro x; by_cases h : x.1=0
                 · simpa only [if_pos h] using A.row p x.1 x.2
                 · simp [h]

theorem terminal_lower (D : PeriodLaw) {i n : Level K} (h : n < i) (a b : I) :
    (A.arrivalChain p).terminal D (i,a) (n,b)=0 := by
  rw [ConservativeGenerator.terminal_entry]
  have tri (t : ℝ) : (t • (A.arrivalChain p).G).BlockTriangular Prod.fst := by
    intro ⟨k,u⟩ ⟨l,v⟩ lt
    change t*(A.jump p k l u v)=0
    rw [A.lower p lt]; simp
  exact integral_eq_zero_of_ae (ae_of_all _ fun t => (tri t).exp h)

noncomputable def emptyPotential := (-(A.jump p 0 0))⁻¹
noncomputable def idleFirst (n : Level K) : Matrix I I ℝ :=
  if n=0 then 0 else A.emptyPotential p * A.jump p 0 n

theorem emptyPotential_nonneg (proper : IsUnit (A.jump p 0 0)) (a b : I) :
    0≤A.emptyPotential p a b := by
  let R := fromPhase (A.jump p 0 0) (fun i j ne => A.jump_nonneg p (fun h => ne (congrArg Prod.snd h)))
    (A.diagonal_row p 0) proper a
  simpa [R,Representation.resolvent,shifted,emptyPotential,fromPhase] using R.resolvent_nonneg 0 a b

theorem idleFirst_nonneg (proper : IsUnit (A.jump p 0 0)) (n : Level K) (a b : I) :
    0≤A.idleFirst p n a b := by
  by_cases hn : n=0
  · simp [idleFirst,hn]
  · rw [idleFirst,if_neg hn]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (A.emptyPotential_nonneg p proper a j)
      (A.jump_nonneg p (fun h => hn (congrArg Prod.fst h).symm)))

theorem idleFirst_total (proper : IsUnit (A.jump p 0 0)) (a : I) :
    ∑ n, ∑ b, A.idleFirst p n a b = 1 := by
  let U := A.emptyPotential p
  have cancel : U * A.jump p 0 0 = -1 := by
    have h := Matrix.nonsing_inv_mul (-(A.jump p 0 0)) ((-(A.jump p 0 0)).isUnit_iff_isUnit_det.mp proper.neg)
    change U * (-(A.jump p 0 0)) = 1 at h
    rw [Matrix.mul_neg] at h; exact neg_eq_iff_eq_neg.mp h
  have row (j : I) : (∑ n : Level K, ∑ b, A.jump p 0 n j b) = 0 := by
    simpa only [Fintype.sum_prod_type] using A.row p 0 j
  have full : (∑ n : Level K, ∑ b, (U*A.jump p 0 n) a b)=0 := by
    simp only [Matrix.mul_apply]
    simp_rw [Finset.sum_comm (f := fun b j => U a j * A.jump p 0 _ j b),←Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [←Finset.mul_sum,row,mul_zero,Finset.sum_const_zero]
  rw [Fin.sum_univ_succ,cancel] at full
  simp [Matrix.one_apply] at full
  rw [Fin.sum_univ_succ]
  simpa [idleFirst,Fin.succ_ne_zero,U] using (show (∑ n : Fin K, ∑ b, (U*A.jump p 0 n.succ) a b)=1 by linarith)

noncomputable def closeOccup (D : PeriodLaw) (θ : ℝ) : Matrix I I ℝ :=
  fun a b => (A.stop p).residual D θ (0,a) (0,b)
noncomputable def closeTerminal (D : PeriodLaw) (n : Level K) : Matrix I I ℝ :=
  fun a b => (A.stop p).terminal D (0,a) (n,b)

theorem close_balance (D : PeriodLaw) {θ : ℝ} (hθ : 0≤θ) (n : Level K) (a b : I) :
    θ * (A.stop p).residual D θ (0,a) (n,b) + (A.closeOccup p D θ * A.jump p 0 n) a b =
      A.closeTerminal p D n a b - (if (0,a)=(n,b) then ConservativeGenerator.durationTransform D θ else 0) := by
  have h := congrFun (congrFun ((A.stop p).residual_balance D hθ) (0,a)) (n,b)
  rw [mul_add,Matrix.mul_smul,Matrix.mul_one] at h
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero] at h
  have e : ((A.stop p).residual D θ * (A.stop p).G) (0,a) (n,b) =
      (A.closeOccup p D θ * A.jump p 0 n) a b := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]
    simp [stop,Fin.succ_ne_zero,closeOccup,Matrix.mul_apply]
  rw [e] at h; exact h

/-- End-of-shutdown flux into a positive level is occupation of the empty
phase times the rate of the very first accepted batch. -/
theorem interrupted (D : PeriodLaw) {n : Level K} (hn : n≠0) :
    A.closeTerminal p D n = A.closeOccup p D 0 * A.jump p 0 n := by
  ext a b
  have h := A.close_balance p D (θ := 0) le_rfl n a b
  simpa [show (0,a)≠(n,b) from fun e => hn (congrArg Prod.fst e).symm] using h.symm

theorem successful (D : PeriodLaw) {θ : ℝ} (hθ : 0≤θ) :
    A.closeOccup p D θ * (θ • 1 + A.jump p 0 0) =
      A.closeTerminal p D 0 - ConservativeGenerator.durationTransform D θ • 1 := by
  rw [mul_add,Matrix.mul_smul,Matrix.mul_one]
  ext a b
  simpa [closeOccup,Matrix.one_apply,mul_ite] using A.close_balance p D hθ 0 a b

end LeanQueueingTheory.Queue.BatchAdmission.Input
