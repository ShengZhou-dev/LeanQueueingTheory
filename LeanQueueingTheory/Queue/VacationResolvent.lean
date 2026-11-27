import LeanQueueingTheory.Queue.VacationResidual

/-! # Starting-level-dependent inverse blocks for residual transforms -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open BatchAdmission Markov Matrix
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}
variable (A : Input I K) (p : BatchAdmission.Policy) (U : Level K → Matrix I I ℝ)

/-- The initial level is retained for whole-batch rejection and at capacity. -/
noncomputable def transfer (i n : Level K) : Matrix I I ℝ :=
    ((if i=n then 1 else 0) + ∑ j ∈ (Finset.Iio n).attach,
       transfer i j.val * A.jump p j.val n) * U n
termination_by n.val
decreasing_by exact (show j.val < n from Finset.mem_Iio.mp j.property)

theorem transfer_eq (i n : Level K) :
    transfer A p U i n = ((if i=n then 1 else 0)+
      ∑ j ∈ Finset.Iio n,transfer A p U i j * A.jump p j n)*U n := by
  rw [transfer]
  rw [Finset.sum_attach (Finset.Iio n) (fun j => transfer A p U i j * A.jump p j n)]

theorem transfer_lower {i n : Level K} (h : n < i) : transfer A p U i n=0 := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    rw [transfer_eq,if_neg h.ne',zero_add,Finset.sum_eq_zero,zero_mul]
    intro j hj; rw [ih j (Finset.mem_Iio.mp hj) ((Finset.mem_Iio.mp hj).trans h),zero_mul]

theorem expand_rows (r s : Level K → I → ℝ) (n : Level K)
    (step : ∀ l≤n,r l=(s l + ∑ j ∈ Finset.Iio l,r j ᵥ* A.jump p j l) ᵥ* U l) :
    r n=∑ i,s i ᵥ* transfer A p U i n := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    have sub (j) (hj : j ∈ Finset.Iio n) : r j = ∑ i, s i ᵥ* transfer A p U i j :=
      ih j (Finset.mem_Iio.mp hj) (fun k hk => step k (hk.trans (Finset.mem_Iio.mp hj).le))
    change r n = ∑ i,s i ᵥ* transfer A p U i n
    rw [step n le_rfl]
    simp_rw [transfer_eq A p U _ n,←vecMul_vecMul,vecMul_add,vecMul_sum]
    rw [←sum_vecMul]; congr 1
    rw [Finset.sum_add_distrib]
    have identity (i : Level K) : s i ᵥ* (if i=n then (1:Matrix I I ℝ) else 0) =
        if i=n then s i else 0 := by split <;> simp
    simp only [identity,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hj
    rw [sub j hj,sum_vecMul]
    simp only [vecMul_vecMul]

/-- Convolve each source row (discounted entries minus endings) with the
inverse blocks. Only levels up through the requested one need be regular. -/
theorem transformed (D : PeriodLaw) (u : Level K × I → ℝ) {θ : ℝ} (hθ : 0≤θ) (n : Level K)
    (regular : ∀ j≤n, (-(θ • 1+A.jump p j j))*U j=1) :
    observed A p D u θ n = ∑ i, source A p D u θ i ᵥ* transfer A p U i n := by
  exact expand_rows A p U _ _ n (fun j hj => level_solve A p D u hθ j _ (regular j hj))

end LeanQueueingTheory.Queue.VacationBoundary
