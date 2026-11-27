import LeanQueueingTheory.Markov.LevelClockRows

/-! # Exact stationary rows for level-dependent skip-free queues -/
namespace LeanQueueingTheory.Markov.LevelClock
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem on_layer (m : ℕ) (f : I → ℝ) :
    HasSum (fun x : ℕ×I => if x.1=m then f x.2 else 0) (∑ j,f j) := by
  apply (hasSum_sum (s:=Finset.univ) (fun j _ => hasSum_ite_eq (m,j) (f j))).congr_fun
  rintro ⟨n,i⟩
  by_cases e : n=m <;> simp [e,Prod.mk.injEq,Ne.symm]

variable (C : LevelClock I)
noncomputable def incomingRow (w : ℕ → I → ℝ) (n : ℕ) : I → ℝ :=
  (if n=0 then 0 else w (n-1) ᵥ* asReal (C.up (n-1)))+
    w n ᵥ* asReal (C.stay n)+w (n+1) ᵥ* asReal (C.down (n+1))

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem column_sum (w : ℕ → I → ℝ) (n : ℕ) (j : I) :
    HasSum (fun x : ℕ×I => w x.1 x.2*((C.clock.kernel x).real {(n,j)}*(C.speed:ℝ))) (C.incomingRow w n j) := by
  have stays := on_layer n (fun i => w n i*(C.stay n i j:ℝ))
  have downs := on_layer (n+1) (fun i => w (n+1) i*(C.down (n+1) i j:ℝ))
  cases n with
  | zero =>
    simp only [incomingRow,if_true,zero_add]
    apply (stays.add downs).congr_fun
    rintro ⟨m,i⟩
    rw [C.scaled]
    by_cases e:m=0 <;> by_cases d:m=1 <;> simp [e,d]
  | succ n =>
    have ups:=on_layer n (fun i => w n i*(C.up n i j:ℝ))
    apply ((ups.add stays).add downs).congr_fun
    rintro ⟨m,i⟩
    rw [C.scaled]
    simp only [Nat.add_right_cancel_iff,mul_add,mul_ite,mul_zero]
    by_cases a:m=n <;> by_cases b:m=n+1 <;> by_cases d:m=n+1+1 <;> simp_all

theorem from_balance (w : ℕ → I → ℝ) (nn : ∀ n i,0≤w n i)
    (unit : HasSum (fun x : ℕ×I => w x.1 x.2) 1)
    (bal : ∀ n,C.incomingRow w n=(C.speed:ℝ) • w n) :
    ∃ π : Measure (ℕ×I), IsProbabilityMeasure π ∧ (∀ t,(Uniformization.transition C.clock.kernel C.speed t).Invariant π) ∧
      ∀ n i,π.real {(n,i)}=w n i := by
  have col (x : ℕ×I) : HasSum (fun y : ℕ×I => w y.1 y.2*(C.clock.kernel y).real {x}) (w x.1 x.2) := by
    have h:=(C.column_sum w x.1 x.2).mul_right ((C.speed:ℝ)⁻¹)
    rw [bal,Pi.smul_apply,smul_eq_mul,mul_right_comm,mul_inv_cancel₀ (NNReal.coe_pos.mpr C.positive).ne',one_mul] at h
    simpa only [mul_assoc,mul_inv_cancel₀ (NNReal.coe_pos.mpr C.positive).ne',mul_one] using h
  obtain ⟨π,hm,inv,at_x⟩:=StationaryLimit.measure_of_balance C.clock.kernel _ (fun x => nn x.1 x.2) unit col
  let := hm
  exact ⟨π,hm,fun _ => Uniformization.invariant _ inv _,fun n i => at_x (n,i)⟩

theorem balance_of_stationary (π : Measure (ℕ×I)) [IsProbabilityMeasure π]
    (steady : ∀ t,(Uniformization.transition C.clock.kernel C.speed t).Invariant π) (n : ℕ) :
    C.incomingRow (fun m i => π.real {(m,i)}) n=(C.speed:ℝ) • fun i => π.real {(n,i)} := by
  have inv:=(Uniformization.invariant_iff _ C.positive π).mp steady
  ext j
  have h:=(StationaryLimit.composition_atoms C.clock.kernel π (n,j)).mul_right (C.speed:ℝ)
  change C.clock.kernel ∘ₘ π=π at inv
  rw [inv] at h
  exact ((C.column_sum (fun m i => π.real {(m,i)}) n j).unique (by simpa only [mul_assoc] using h)).trans (mul_comm _ _)

end LeanQueueingTheory.Markov.LevelClock
