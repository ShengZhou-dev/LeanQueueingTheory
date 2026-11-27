import LeanQueueingTheory.Queue.BatchPhaseChain
import LeanQueueingTheory.Markov.PhaseObservationPath

/-! # Recursive terminal probabilities for PBAS and WBAS (Theorems 7.15–16) -/
namespace LeanQueueingTheory.Queue.BatchAdmission.Input
open Matrix Markov Markov.PhaseType Markov.PhaseObservation MeasureTheory
open scoped Kronecker
variable {K : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (A : Input I K) (p : Policy) (S : Representation J)

noncomputable def blockAt (i n : Level K) : Matrix (I×J) (I×J) ℝ :=
  generator p A.silent A.batch S.generator i n

theorem block_diagonal (n : Level K) : A.blockAt p S n n = sumGenerator (A.jump p n n) S.generator := by
  ext ⟨a,j⟩ ⟨b,l⟩
  rw [blockAt,← A.combined_block p S n n]
  change A.jump p n n a b*(1 : Matrix J J ℝ) j l + (1 : Matrix (Level K×I) (Level K×I) ℝ) (n,a) (n,b)*_ =
    A.jump p n n a b*(1 : Matrix J J ℝ) j l + (1 : Matrix I I ℝ) a b*_
  simp [Matrix.one_apply]

theorem block_unit (n : Level K) : IsUnit (-(A.blockAt p S n n)) := by
  rw [A.block_diagonal]
  exact (sumGenerator_unit _ (fun a b hab => A.jump_nonneg p (fun e => hab (congrArg Prod.snd e)))
    (A.diagonal_row p n) S).neg

noncomputable def levelOccupation (a : I) (n : Level K) (q : I×J) : ℝ :=
  occupation (A.arrivalChain p) S (0,a) ((n,q.1),q.2)

noncomputable def entrance (a : I) (n : Level K) (q : I×J) : ℝ :=
  if (0,a)=(n,q.1) then S.initial q.2 else 0

/-- Segregate the phases by queue level in the full transient balance equation.
The entry row includes the initial service phase and arrival phase. -/
theorem level_balance (a : I) (n : Level K) (q : I×J) :
    (∑ i, (A.levelOccupation p S a i ᵥ* A.blockAt p S i n) q) = -entrance S a n q := by
  have h := congrFun (balance (A.arrivalChain p) S (0,a)) ((n,q.1),q.2)
  rw [vecMul_neg] at h
  change -((occupation (A.arrivalChain p) S (0,a) ᵥ* combined (A.arrivalChain p) S) ((n,q.1),q.2)) = entrance S a n q at h
  change (∑ i, (A.levelOccupation p S a i ᵥ* A.blockAt p S i n) q) = _
  rw [←h,neg_neg]
  simp only [vecMul,dotProduct,Fintype.sum_prod_type]
  simp only [combined,levelOccupation,blockAt,A.combined_block]

/-- The inverse in the diagonal recursion exists also at full capacity, where
the PBAS diagonal contains every batch and the WBAS diagonal contains the
rejected tail. The sum over earlier levels is empty at level zero. -/
theorem service_recursion (a : I) (n : Level K) :
    A.levelOccupation p S a n = (entrance S a n +
      ∑ i ∈ Finset.Iio n, A.levelOccupation p S a i ᵥ* A.blockAt p S i n) ᵥ* (-(A.blockAt p S n n))⁻¹ := by
  let f := fun i => A.levelOccupation p S a i ᵥ* A.blockAt p S i n
  have hs : (∑ i, f i) = (∑ i ∈ Finset.Iio n, f i) + f n := by
    rw [add_comm (∑ i ∈ Finset.Iio n, f i) (f n),←Finset.sum_insert (s := Finset.Iio n) (a := n) (f := f) (by simp)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have lt : n < i := by simp at hi; omega
    simp [f,blockAt,lower_zero _ _ _ _ _ _ lt]
  have how : A.levelOccupation p S a n ᵥ* (-(A.blockAt p S n n)) = entrance S a n + ∑ i ∈ Finset.Iio n, f i := by
    rw [vecMul_neg]
    ext q
    have h := A.level_balance p S a n q
    change (∑ i, f i q) = -entrance S a n q at h
    rw [← Finset.sum_apply,hs] at h
    change (∑ i ∈ Finset.Iio n, f i) q + f n q = _ at h
    change -(f n q) = entrance S a n q + _
    linarith
  change _ = (entrance S a n + ∑ i ∈ Finset.Iio n, f i) ᵥ* _
  rw [←how,vecMul_vecMul,mul_nonsing_inv _ ((-(A.blockAt p S n n)).isUnit_iff_isUnit_det.mp (A.block_unit p S n)),vecMul_one]

/-- Identify each right-hand side B_n = A_n (I ⊗ T⁰) with its
probability on the independent service, clock and phase path space. -/
theorem service_terminal [MeasurableSpace I] [MeasurableSingletonClass I]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → ContinuousTime.Epochs) (he : ∀ k, Measurable (fun w => (e w).time k))
    (hN : ContinuousTime.IsPoissonProcess (fun t w => (e w).count t) (A.arrivalChain p).rate P)
    (a b : I) (n : Level K) :
    (S.lifetime.prod (P.prod (RandomMapChain.law (A.arrivalChain p).kernel))).real
      {z | RandomMapChain.state ((e z.2.1).count z.1) (0,a) z.2.2 = (n,b)} =
      ∑ l, A.levelOccupation p S a n (b,l)*S.exitRate l :=
  path_terminal (A.arrivalChain p) S P e he hN (0,a) (n,b)

end LeanQueueingTheory.Queue.BatchAdmission.Input
