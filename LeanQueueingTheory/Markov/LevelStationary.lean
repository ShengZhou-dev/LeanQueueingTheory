import LeanQueueingTheory.Markov.LevelBlocks

/-! # The actual stationary layers equal the matrix-geometric solution -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Green.Blocks
open Matrix MarkedEpochs
open scoped ENNReal
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] (Q : Blocks J I)

theorem stationary_layers (p : PMF (State J I)) (stat : act p Q.step=p) (rows : ∀ x,∑' y,Q.step x y=1)
    (o : J) (reach : ∀ x,Relation.ReflTransGen (fun i j => 0<Q.step i j) x (.inl o)) (n : ℕ) :
    layer p n=layer p 0*(rate Q.up Q.stay Q.down)^n := by
  let F:=layer p
  let A:=F 0*Q.up
  let X:=potential Q.up Q.stay Q.down A
  have original (k : ℕ) : F k=inject (lowRow p*Q.enter) k+receive Q.up Q.stay Q.down F k := by
    simpa only [stat] using Q.layer_balance p k
  have up (k : ℕ) : F (k+1)=receive Q.up Q.stay Q.down F (k+1) := by simpa only [inject,zero_add] using original (k+1)
  have tail:=shifted_balance _ _ _ up
  have below : X≤fun k => F (k+1) := least _ _ _ A _ (fun k => (tail k).ge)
  let q : Row (State J I) := fun s => match s with
    | .inl j => p (.inl j)
    | .inr (0,i) => p (.inr (0,i))
    | .inr (k+1,i) => X k () i
  have low : lowRow q=lowRow p := rfl
  have first : layer q 0=F 0 := rfl
  have high (k : ℕ) : layer q (k+1)=X k := by ext u j; cases u; rfl
  have le : q≤p := by
    rintro (j|⟨k,i⟩); exact le_rfl
    cases k with | zero => exact le_rfl | succ k => exact below k () i
  have super : act q Q.step≤q := by
    rintro (j|⟨k,i⟩)
    · have h:=Q.low_balance q
      rw [low,first] at h
      exact (congrArg (fun a : Mat Unit J => a () j) (h.trans ((Q.low_balance p).symm.trans (congrArg lowRow stat)))).le
    · have h:=Q.layer_balance q k
      rw [low] at h
      cases k with
      | zero =>
        have le' : layer q≤F:=fun n _ j => le (.inr (n,j))
        exact (congrArg (fun a : Mat Unit I => a () i) h).le.trans ((add_le_add_right
          (receive_mono _ _ _ le' 0 () i) _).trans_eq ((congrArg (fun a : Mat Unit I => a () i) (original 0)).symm))
      | succ k =>
        rw [inject,zero_add] at h
        have eq:=balance Q.up Q.stay Q.down A k
        cases k with
        | zero =>
          simp only [receive,first,high] at h
          simp only [inject,receive] at eq
          exact (congrArg (fun a : Mat Unit I => a () i) (h.trans (by simpa only [add_assoc,X,A] using eq.symm))).le
        | succ k =>
          simp only [receive,high] at h
          simp only [inject,zero_add,receive] at eq
          exact (congrArg (fun a : Mat Unit I => a () i) (h.trans eq.symm)).le
  have same:=anchor Q.step rows p stat q le super (.inl o) rfl reach
  cases n with
  | zero => simp only [pow_zero,Matrix.mul_one]
  | succ n =>
    calc
      layer p (n+1)=X n := (congrArg (fun v => layer v (n+1)) same).symm.trans (high n)
      _ = potential Q.up Q.stay Q.down A 0*rate Q.up Q.stay Q.down^n := geometric _ _ _ A n
      _ = _ := by rw [at_zero,pow_succ']; simp only [F,A,rate,Matrix.mul_assoc]

end LeanQueueingTheory.Markov.QuasiBirthDeath.Green.Blocks
