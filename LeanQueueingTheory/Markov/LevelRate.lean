import LeanQueueingTheory.Markov.LevelPotential

/-! # Censoring one level and the minimal nonnegative rate matrix -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Green
open Matrix
open scoped ENNReal
variable {I J : Type*} [Fintype I] [DecidableEq I] (B S D : Mat I I)

omit [DecidableEq I] in
theorem shifted_balance {x : Layers J I}
    (eq : ∀ n,x (n+1)=receive B S D x (n+1)) (n : ℕ) :
    x (n+1)=inject (x 0*B) n+receive B S D (fun k => x (k+1)) n := by
  rw [eq n]
  cases n with
  | zero => simp only [receive,inject,add_assoc]
  | succ n => simp only [receive,inject,zero_add]

omit [DecidableEq I] in
theorem cut (C : Mat J I) (n : ℕ) :
    potential B S D C (n+1)=potential B S D (potential B S D C 0*B) n := by
  let F:=potential B S D C
  let A:=F 0*B
  let X:=potential B S D A
  have up (n : ℕ) : F (n+1)=receive B S D F (n+1) := by
    simpa only [inject,zero_add] using balance B S D C (n+1)
  have tail:=shifted_balance B S D up
  have below : X≤fun k => F (k+1) := least B S D A _ (fun k => (tail k).ge)
  let y : Layers J I := fun k => match k with | 0 => F 0 | m+1 => X m
  have sup (k : ℕ) : inject C k+receive B S D y k≤y k := by
    cases k with
    | zero =>
      have m : y≤F := by intro j; cases j with | zero => exact le_rfl | succ j => exact below j
      intro i j
      exact (add_le_add_right (receive_mono B S D m 0 i j) _).trans_eq (congrArg (fun a : Mat J I => a i j) (balance B S D C 0)).symm
    | succ k =>
      have eq:=balance B S D A k
      cases k with
      | zero => simpa only [inject,receive,y,zero_add,add_assoc,X,A] using eq.ge
      | succ k => simpa only [inject,receive,y,zero_add,X] using eq.ge
  exact le_antisymm (least B S D C y sup (n+1)) (below n)

noncomputable def rate := B*potential B S D (1:Mat I I) 0

theorem at_zero (C : Mat J I) : potential B S D C 0=C*potential B S D (1:Mat I I) 0 := by
  simpa only [Matrix.mul_one] using linear B S D C (1:Mat I I) 0

theorem geometric (C : Mat J I) (n : ℕ) :
    potential B S D C n=potential B S D C 0*rate B S D^n := by
  induction n generalizing C with
  | zero => simp only [pow_zero,Matrix.mul_one]
  | succ n ih =>
    rw [cut B S D C n,ih,at_zero B S D (potential B S D C 0*B),pow_succ']
    simp only [rate,Matrix.mul_assoc]

theorem rate_equation :
    rate B S D=B+rate B S D*S+rate B S D^2*D := by
  let R:=rate B S D
  have e:=balance B S D B 0
  have id : potential B S D B 0=R:=at_zero B S D B
  simp only [inject,receive] at e
  rw [geometric B S D B 1,pow_one,id] at e
  change R=B+(R*S+R*R*D) at e
  simpa only [pow_two,add_assoc] using e

theorem rate_least (T : Mat I I) (sup : B+T*S+T^2*D≤T) : rate B S D≤T := by
  let x : Layers I I:=fun n => T^(n+1)
  have test (n : ℕ) : inject B n+receive B S D x n≤x n := by
    cases n with
    | zero => simpa only [inject,receive,x,Nat.zero_add,pow_one,add_assoc] using sup
    | succ n =>
      have mult : T^(n+1)*(B+T*S+T^2*D)≤T^(n+1)*T := by
        intro i j; exact Finset.sum_le_sum fun k _ => mul_le_mul_right (sup k j) _
      simpa only [inject,receive,zero_add,x,Matrix.mul_add,←Matrix.mul_assoc,←pow_add,←pow_succ] using mult
  have e:=least B S D B x test 0
  rw [at_zero] at e
  simpa only [rate,x,Nat.zero_add,pow_one] using e

end LeanQueueingTheory.Markov.QuasiBirthDeath.Green
