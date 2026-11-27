import LeanQueueingTheory.Markov.CountableExhaustion
import LeanQueueingTheory.Markov.ReversibleKernel

/-! # Nonexplosive countable transitions and detailed balance without a rate bound -/
namespace LeanQueueingTheory.Markov.CountableGenerator
open Matrix NormedSpace MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable (C : CountableGenerator)

/-- No probability escapes through arbitrarily distant states in finite time. -/
def Regular : Prop := ∀ (t : ℝ≥0) (i : ℕ), ∑' j,C.entry t i j=1

noncomputable def transition (t : ℝ≥0) : Kernel ℕ ℕ where
  toFun i := Measure.sum (fun j => C.entry t i j • Measure.dirac j)
  measurable' := .of_discrete

theorem atom (t : ℝ≥0) (i j : ℕ) : C.transition t i {j}=C.entry t i j := by
  change (Measure.sum _) _=_
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  simp [Measure.smul_apply,Measure.dirac_apply',Set.indicator_apply,eq_comm]

theorem mass (t : ℝ≥0) (i : ℕ) : C.transition t i univ=∑' j,C.entry t i j := by
  change (Measure.sum _) _=_
  simp [Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply]

theorem markov (reg : C.Regular) (t : ℝ≥0) : IsMarkovKernel (C.transition t) :=
  ⟨fun i => ⟨(C.mass t i).trans (reg t i)⟩⟩

theorem kernel_zero : C.transition 0 = Kernel.id := by
  ext i : 1
  apply Measure.ext_of_singleton; intro j
  rw [C.atom,NNReal.coe_zero,C.identity,Kernel.id_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [Set.indicator_apply]

theorem kernel_add (s t : ℝ≥0) : C.transition (s+t)=C.transition t ∘ₖ C.transition s := by
  ext i : 1
  apply Measure.ext_of_singleton; intro j
  rw [C.atom,NNReal.coe_add,C.compose s.coe_nonneg t.coe_nonneg,Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
    lintegral_countable']
  simp_rw [C.atom,mul_comm (C.entry t _ j)]

private theorem finite_balance (w : ℕ → ℝ) (balance : ∀ i j,w i*C.Q i j=w j*C.Q j i)
    (n : ℕ) (t : ℝ) (i j : Fin n) : w i*C.finite n t i j=w j*C.finite n t j i := by
  let G := t • C.box n
  have d (a b : Fin n) : w a*G a b=w b*G b a := by
    change w a*(t*C.Q a b)=w b*(t*C.Q b a)
    rw [mul_left_comm,mul_left_comm (w b),balance]
  have pow_bal (m : ℕ) (a b : Fin n) : w a*(G^m) a b = w b*(G^m) b a := by
    induction m generalizing a b with
    | zero => by_cases e : a=b <;> simp [e,Ne.symm]
    | succ m ih =>
      conv_lhs => rw [pow_succ,Matrix.mul_apply,Finset.mul_sum]
      conv_rhs => rw [pow_succ',Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      calc
        _ = (w a*(G^m) a k)*G k b := (mul_assoc ..).symm
        _ = (w b*G b k)*(G^m) k a := by rw [ih,mul_right_comm,d]
        _ = _ := mul_assoc ..
  have L := (Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) G) i) j).mul_left (w i)
  have R := (Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) G) j) i).mul_left (w j)
  apply L.unique
  apply R.congr_fun; intro m
  simp only [Matrix.smul_apply,smul_eq_mul]; rw [mul_left_comm,mul_left_comm (w j),pow_bal]

theorem entry_balance (w : ℕ → ℝ) (hn : ∀ i,0≤w i) (balance : ∀ i j,w i*C.Q i j=w j*C.Q j i)
    (t : ℝ≥0) (i j : ℕ) : ENNReal.ofReal (w i)*C.entry t i j=ENNReal.ofReal (w j)*C.entry t j i := by
  unfold entry; rw [ENNReal.mul_iSup,ENNReal.mul_iSup]
  apply iSup_congr; intro n
  by_cases hi : i<n <;> by_cases hj : j<n
  · simp only [killedEntry,dif_pos hi,dif_pos hj,←ENNReal.ofReal_mul (hn _)]
    exact congrArg ENNReal.ofReal (C.finite_balance w balance n t ⟨i,hi⟩ ⟨j,hj⟩)
  all_goals simp [killedEntry,hi,hj]

theorem reversible (reg : C.Regular) (π : Measure ℕ) [IsProbabilityMeasure π]
    (balance : ∀ i j,π.real {i}*C.Q i j=π.real {j}*C.Q j i) (t : ℝ≥0) :
    (C.transition t).IsReversible π := by
  let := C.markov reg t
  apply (Reversibility.singleton_iff _ _).mpr; intro i j
  simpa only [C.atom,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    C.entry_balance (fun i => π.real {i}) (fun _ => measureReal_nonneg) balance t i j

end LeanQueueingTheory.Markov.CountableGenerator
