import LeanQueueingTheory.Markov.TruncationMass

/-! # A nonexplosive generator for which the printed matrix power series is undefined

Each excursion leaves the origin at rate one and returns after an exponential
holding time. Excursions to rare states can have arbitrarily large return rates.
-/
namespace LeanQueueingTheory.Markov.CountableGenerator.Star
open MeasureTheory Filter Matrix
open scoped Topology
set_option backward.isDefEq.respectTransparency false

private noncomputable def q : ℕ → ℕ → ℝ
  | 0,0 => -1
  | 0,k+1 => (1/2)^(k+1)
  | i+1,0 => 2^(i+1)
  | i+1,k+1 => if i=k then -(2^(i+1)) else 0

noncomputable def chain : CountableGenerator where
  Q := q
  off i j ne := by
    rcases i with _|i <;> rcases j with _|k
    · exact (ne rfl).elim
    · change 0≤(1/2:ℝ)^(k+1); positivity
    · change 0≤(2:ℝ)^(i+1); positivity
    · exact (if_neg (fun h => ne (congrArg Nat.succ h))).ge
  row i := by
    cases i with
    | zero =>
      rw [←hasSum_nat_add_iff' 1]
      have h := (hasSum_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num)).mul_right (1/2)
      norm_num at h
      simpa [q,pow_succ] using h
    | succ i =>
      rw [←hasSum_nat_add_iff' 1]
      have h := hasSum_pi_single i (-((2:ℝ)^(i+1)))
      simp only [Finset.sum_range_one,q,zero_sub]
      apply h.congr_fun; intro k
      by_cases e : i=k <;> simp [e,Ne.symm]

private theorem partial_mass (n : ℕ) : ∑ k : Fin n,(1/2:ℝ)^(k.val+1)=1-(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last]; rw [ih,pow_succ]; ring

theorem nonexplosive : chain.Regular := by
  apply chain.regular_of_escape (fun n => (1/2:ℝ)^n) (fun _ => by positivity)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  intro n i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ]
    change -((1/2:ℝ)^n) ≤ -1+∑ k : Fin n,(1/2:ℝ)^(k.val+1)
    rw [partial_mass]; linarith
  | succ i =>
    rw [Fin.sum_univ_succ]
    change -((1/2:ℝ)^n) ≤ 2^(i.val+1) + ∑ k : Fin n,if i.val=k.val then -(2:ℝ)^(i.val+1) else 0
    simp only [Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,if_true,add_neg_cancel]
    exact neg_nonpos.mpr (by positivity)

/-- Already the (0,0) entry of the second matrix power has divergent sum. -/
theorem undefined_square : ¬Summable (fun k => chain.Q 0 k*chain.Q k 0) := by
  intro h
  have eq : (fun k : ℕ => chain.Q 0 (k+1)*chain.Q (k+1) 0) = fun _ => (1:ℝ) := by
    funext k; change (1/2:ℝ)^(k+1)*2^(k+1)=1; rw [←mul_pow]; norm_num
  have tail := (summable_nat_add_iff 1).2 h
  rw [eq] at tail
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds tail.tendsto_atTop_zero)

end LeanQueueingTheory.Markov.CountableGenerator.Star
