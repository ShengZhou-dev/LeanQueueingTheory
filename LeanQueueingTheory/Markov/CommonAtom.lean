import LeanQueueingTheory.Markov.FiniteStationaryRow

/-! # Convergence of a finite stochastic matrix with a common accessible atom -/
namespace LeanQueueingTheory.Markov.FiniteInvariant
open Matrix Filter
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
  (nn : ∀ i j,0≤A i j) (row : ∀ i,∑ j,A i j=1)

include nn row
theorem stochastic_pow (m : ℕ) : (∀ i j,0≤(A^m) i j) ∧ ∀ i,∑ j,(A^m) i j=1 := by
  induction m with
  | zero => simp [Matrix.one_apply]; exact fun _ _ => by split <;> norm_num
  | succ m ih =>
    rw [pow_succ]; constructor
    · intro i j; exact Finset.sum_nonneg fun l _ => mul_nonneg (ih.1 i l) (nn l j)
    · intro i; simp only [Matrix.mul_apply]; rw [Finset.sum_comm]; simp only [←Finset.mul_sum,row,mul_one,ih.2]

omit nn row [DecidableEq I] in
private theorem contraction_row (K : Matrix I I ℝ) (c : ℝ) (nonneg : ∀ i j,0≤K i j) (sums : ∀ i,∑ j,K i j=c)
    (d : I → ℝ) : (∑ j,|(d ᵥ* K) j|)≤(∑ j,|d j|)*c := by
  calc
    _ ≤ ∑ j,∑ i,|d i*K i j| := Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by rw [Finset.sum_comm]; simp only [abs_mul,abs_of_nonneg (nonneg _ _),←Finset.mul_sum,sums,←Finset.sum_mul]

theorem common_atom_limit (L : ℕ) (length : 0<L) (o : I) (ε : ℝ) (positive : 0<ε)
    (atom : ∀ i,ε≤(A^L) i o) (p : I → ℝ) (mass : ∑ j,p j=1) (inv : p ᵥ* A=p) (i j : I) :
    Tendsto (fun n : ℕ => (A^n) i j) atTop (𝓝 (p j)) := by
  let d (n : ℕ) := (fun j => (A^n) i j)-p
  let dist (n : ℕ) := ∑ l,|d n l|
  have D0 (n : ℕ) : ∑ l,d n l=0 := by simp only [d,Pi.sub_apply,Finset.sum_sub_distrib,(stochastic_pow A nn row n).2,mass,sub_self]
  have pinv (m : ℕ) : p ᵥ* A^m=p := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,←vecMul_vecMul,ih,inv]
  have advance (n m : ℕ) : d n ᵥ* A^m=d (n+m) := by dsimp only [d]; rw [sub_vecMul,pinv,pow_add]; rfl
  let K := fun x y => (A^L) x y-(if y=o then ε else 0)
  have Kpos (x y) : 0≤K x y := by by_cases h : y=o <;> simp [K,h,atom,(stochastic_pow A nn row L).1]
  have Ksum (x) : ∑ y,K x y=1-ε := by simp [K,Finset.sum_sub_distrib,(stochastic_pow A nn row L).2]
  have nonneg : 0≤1-ε := (Ksum o) ▸ Finset.sum_nonneg (fun y _ => Kpos o y)
  have Kact (n : ℕ) : d n ᵥ* K=d (n+L) := by
    rw [←advance n L]; ext y
    simp only [vecMul,dotProduct,K,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,D0,zero_mul,sub_zero]
  have block (n : ℕ) : dist (n+L)≤dist n*(1-ε) := by
    have e:=contraction_row K _ Kpos Ksum (d n); rw [Kact] at e; exact e
  have mono (n m : ℕ) : dist (n+m)≤dist n := by
    have h:=contraction_row (A^m) 1 (stochastic_pow A nn row m).1 (stochastic_pow A nn row m).2 (d n)
    rwa [advance,mul_one] at h
  have geom (m : ℕ) : dist (m*L)≤dist 0*(1-ε)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,pow_succ,←mul_assoc]; exact (block _).trans (mul_le_mul_of_nonneg_right ih nonneg)
  have bound (n : ℕ) : |(A^n) i j-p j|≤dist 0*(1-ε)^(n/L) := by
    have le := Finset.single_le_sum (f := fun l => |d n l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)
    have eq : n/L*L+n%L=n := by rw [Nat.mul_comm,Nat.div_add_mod]
    exact le.trans (((eq ▸ mono (n/L*L) (n%L))).trans (geom _))
  have divTop : Tendsto (fun n : ℕ => n/L) atTop atTop := tendsto_atTop.mpr (fun m =>
    (eventually_ge_atTop (m*L)).mono (fun _ h => (Nat.le_div_iff_mul_le length).mpr h))
  have conv : Tendsto (fun n : ℕ => dist 0*(1-ε)^(n/L)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg (by linarith : 1-ε<1)).comp
      divTop |>.const_mul (dist 0)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => abs_nonneg _) bound conv)

end LeanQueueingTheory.Markov.FiniteInvariant
