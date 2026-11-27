import LeanQueueingTheory.Queue.MPH1Population
import LeanQueueingTheory.Markov.LevelClockNormalization

/-! # Explicit calendar-time probabilities of the unlimited and finite M/PH/1 -/
namespace LeanQueueingTheory.Queue.MPH1
open Matrix Markov Markov.PhaseType MeasureTheory ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (S : Representation I) (a : ℝ≥0)

noncomputable def weights (q : ℕ → ℝ≥0) : ℕ → I → ℝ
  | 0 => beta S
  | n+1 => (q n:ℝ) • (weights q n ᵥ* (A S (q (n+1)))⁻¹)

theorem weights_nonnegative (q : ℕ → ℝ≥0) (n : ℕ) (i : I) : 0≤weights S q n i := by
  induction n generalizing i with
  | zero => exact (S.initial i).coe_nonneg
  | succ n ih =>
    apply mul_nonneg (q n).coe_nonneg
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (ih j) (A_inverse_nonneg S _ j i))

theorem weights_equation (q : ℕ → ℝ≥0) (n : ℕ) :
    weights S q (n+1) ᵥ* A S (q (n+1))=(q n:ℝ) • weights S q n := by
  rw [weights,smul_vecMul,vecMul_vecMul,nonsing_inv_mul _ ((A S _).isUnit_iff_isUnit_det.mp (A_unit_all S _)),vecMul_one]

theorem uniform_weights (n : ℕ) : weights S (fun _ => a) n=beta S ᵥ* (rate S a)^n := by
  induction n with
  | zero => simp [weights]
  | succ n ih => rw [weights,ih,pow_succ,←vecMul_vecMul,rate,vecMul_smul]

theorem weights_sum (stable : load S a<1) :
    HasSum (fun n : ℕ => ∑ i,weights S (fun _ => a) n i) (1-load S a)⁻¹ := by
  have h := (S.pairing ones).hasSum (rate_series S a stable)
  have val : S.pairing ones (1-rate S a)⁻¹=(1-load S a)⁻¹ := by
    rw [S.pairing_eq,resolvent_ones S a stable,dotProduct_add,dotProduct_smul,smul_eq_mul]
    change beta S ⬝ᵥ ones+(a:ℝ)/(1-load S a)*(beta S ⬝ᵥ life S)=_
    rw [beta_one]; field_simp [(sub_pos.mpr stable).ne']; unfold load; ring
  rw [val] at h
  apply h.congr_fun
  intro n; rw [S.pairing_eq,dotProduct_mulVec,uniform_weights]
  simp [dotProduct,ones]

noncomputable def finiteAcceptance (a : ℝ≥0) (k n : ℕ) := if n<k+1 then a else 0
theorem finite_bound (k n : ℕ) : finiteAcceptance a k n≤a := by unfold finiteAcceptance; split <;> simp_all

theorem finite_rows (k n : ℕ) (h : n≤k) : weights S (finiteAcceptance a k) n=beta S ᵥ* (rate S a)^n := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    have e : finiteAcceptance a k n=a:=if_pos (by omega)
    have f : finiteAcceptance a k (n+1)=a:=if_pos (by omega)
    rw [weights,e,f,ih (by omega),pow_succ,←vecMul_vecMul,rate,vecMul_smul]

theorem last_row (k : ℕ) : weights S (finiteAcceptance a k) (k+1)=
    (a:ℝ) • ((beta S ᵥ* (rate S a)^k) ᵥ* (-S.generator)⁻¹) := by
  rw [weights,finite_rows S a k k le_rfl]
  simp [finiteAcceptance,A,B]

theorem above_cap (k n : ℕ) (h : k+1<n) : weights S (finiteAcceptance a k) n=0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [weights,show finiteAcceptance a k n=0 from if_neg (by omega),NNReal.coe_zero,zero_smul]

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem infinite_calendar (stable : load S a<1) : let C:=population S a (fun _ => a) (fun _ => le_rfl)
    ∃ π : Measure (ℕ×I), IsProbabilityMeasure π ∧ (∀ t,(Uniformization.transition C.clock.kernel C.speed t).Invariant π) ∧
      ∀ n i,π.real {(n,i)}=(1-load S a)*(beta S ᵥ* (rate S a)^n) i := by
  let q:=fun (_ : ℕ) => a
  have bal:=balance S a q (fun _ => le_rfl) (weights S q) 1 (by simp [weights]) (weights_equation S q)
  obtain ⟨π,hm,inv,e⟩:=(population S a q (fun _ => le_rfl)).normalized _ (weights_nonnegative S q)
    (inv_pos.mpr (sub_pos.mpr stable)) (weights_sum S a stable) bal
  exact ⟨π,hm,inv,fun n i => by simpa only [q,inv_inv,uniform_weights] using e n i⟩

theorem finite_calendar (k : ℕ) : let q:=finiteAcceptance a k
    let C:=population S a q (finite_bound a k)
    let Z:=∑ n ∈ Finset.range (k+2),∑ i,weights S q n i
    ∃ π : Measure (ℕ×I),IsProbabilityMeasure π ∧ (∀ t,(Uniformization.transition C.clock.kernel C.speed t).Invariant π) ∧
      ∀ n i,π.real {(n,i)}=Z⁻¹*weights S q n i := by
  let q:=finiteAcceptance a k
  have bal:=balance S a q (finite_bound a k) (weights S q) 1 (by simp [weights]) (weights_equation S q)
  have z : (∑ i,weights S q 0 i)=1:=by change (∑ i,(S.initial i:ℝ))=1; exact_mod_cast S.normalized
  have pos : 0<∑ n ∈ Finset.range (k+2),∑ i,weights S q n i := by
    apply lt_of_lt_of_le (b:=∑ i,weights S q 0 i) (by rw [z]; exact zero_lt_one)
    exact Finset.single_le_sum (fun n _ => Finset.sum_nonneg fun i _ => weights_nonnegative S q n i)
      (Finset.mem_range.mpr (show 0<k+2 by omega))
  exact (population S a q (finite_bound a k)).finite_weights _ (weights_nonnegative S q) (k+1) (above_cap S a k) pos bal

end LeanQueueingTheory.Queue.MPH1
