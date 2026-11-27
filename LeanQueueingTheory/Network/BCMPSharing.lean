import LeanQueueingTheory.Network.BCMPPositions

/-! # Processor sharing and infinite-server centers on phase-population vectors -/
namespace LeanQueueingTheory.Network.BCMP.Sharing
open NodeTransfer Function
open scoped ENNReal NNReal
variable {A : Type*} [Fintype A] [DecidableEq A]

inductive Policy | processor | infinite

noncomputable def factor : Policy → ℕ → ℝ≥0∞
  | .processor,n => n.factorial
  | .infinite,_ => 1

noncomputable def fraction : Policy → ℕ → ℝ≥0∞
  | .processor,n => (n:ℝ≥0∞)⁻¹
  | .infinite,_ => 1

theorem factor_step (p : Policy) (n : ℕ) :
    factor p (n+1)*fraction p (n+1)=factor p n := by
  cases p with
  | infinite => simp [factor,fraction]
  | processor =>
    simp only [factor,fraction,Nat.factorial_succ,Nat.cast_mul]
    rw [mul_right_comm,ENNReal.mul_inv_cancel (by exact_mod_cast Nat.succ_ne_zero n) (by simp),one_mul]

def size (n : A → ℕ) := ∑ i,n i

theorem size_add (n : A → ℕ) (a : A) : size (addCustomer n a)=size n+1 := by
  have eq (j) : addCustomer n a j=n j+(if j=a then 1 else 0) := by
    by_cases h : j=a <;> simp [addCustomer,h]
  simp [size,eq,Finset.sum_add_distrib]

noncomputable def positions (p : Policy) : Positions A (A → ℕ) where
  insert a x y := if y=addCustomer x a then 1 else 0
  serve a x y := if x=addCustomer y a then (x a:ℝ≥0∞)*fraction p (size x) else 0

noncomputable def countWeight (z : ℝ≥0∞) (n : ℕ) := z^n*(n.factorial:ℝ≥0∞)⁻¹

private theorem count_step (z : ℝ≥0∞) (n : ℕ) :
    countWeight z (n+1)*(n+1:ℕ)=z*countWeight z n := by
  have nz : ((n+1:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [countWeight,countWeight,Nat.factorial_succ,Nat.cast_mul,ENNReal.mul_inv (Or.inl nz) (Or.inl (by simp)),pow_succ]
  calc
    _ = z*(z^n*(n.factorial:ℝ≥0∞)⁻¹)*(((n+1:ℕ):ℝ≥0∞)⁻¹*((n+1:ℕ):ℝ≥0∞)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel nz (by simp),mul_one]

noncomputable def weight (p : Policy) (z : A → ℝ≥0∞) (n : A → ℕ) :=
  factor p (size n)*∏ i,countWeight (z i) (n i)

theorem adjacent (p : Policy) (z : A → ℝ≥0∞) (n : A → ℕ) (a : A) :
    weight p z (addCustomer n a)*(((n a+1:ℕ):ℝ≥0∞)*fraction p (size n+1))=z a*weight p z n := by
  let rest := ∏ i ∈ Finset.univ.erase a,countWeight (z i) (n i)
  have prod (x : A → ℕ) : (∏ i,countWeight (z i) (x i))=
      countWeight (z a) (x a)*(∏ i ∈ Finset.univ.erase a,countWeight (z i) (x i)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm
  have other : (∏ i ∈ Finset.univ.erase a,countWeight (z i) (addCustomer n a i))=rest := by
    apply Finset.prod_congr rfl; intro i hi; rw [addCustomer,update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [weight,weight,size_add,prod (addCustomer n a),prod n,other,show addCustomer n a a=n a+1 from update_self ..]
  change _=z a*(factor p (size n)*(countWeight (z a) (n a)*rest))
  calc
    _=(factor p (size n+1)*fraction p (size n+1))*
      ((countWeight (z a) (n a+1)*((n a+1:ℕ):ℝ≥0∞))*rest) := by ac_rfl
    _=_ := by rw [factor_step,count_step]; ac_rfl

variable {C P : Type*} [Fintype C] [Fintype P] [DecidableEq C] [DecidableEq P]
  (p : Policy) (ph : C → Phases P) (v : C → ℝ≥0)

theorem paired : Positions.Paired (positions p) ph v (weight p (Positions.load ph v)) := by
  constructor
  · intro a x; simp [positions,total]
  · intro a x y; by_cases h : x=addCustomer y a
    · subst x; simp only [positions,if_true,mul_one,size_add,show addCustomer y a a=y a+1 from update_self ..]; exact adjacent p (Positions.load ph v) y a
    · simp [positions,h]

theorem balanced :
    Balanced ((positions (A := C × P) p).center ph) v (weight p (Positions.load ph v)) :=
  Positions.balanced (paired p ph v)

end LeanQueueingTheory.Network.BCMP.Sharing
