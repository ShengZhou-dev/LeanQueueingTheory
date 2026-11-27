import LeanQueueingTheory.Markov.PhaseRenewalFunction
import LeanQueueingTheory.Queue.MPH1Rate
import LeanQueueingTheory.Markov.BlockClock

/-! # Nonnegative marked intensities of a PH waiting time

One tick either advances silently or terminates a lifetime. An arrival
clock restarts even when its customer is blocked. A service clock starts
the next job only when customers remain. -/
namespace LeanQueueingTheory.Queue.PhaseClock
open Markov PhaseType BatchMarkov Matrix
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (A : Representation I)
noncomputable abbrev speed := (ofPH A).speed
noncomputable def silent (i j : I) : ℝ≥0 :=
  ⟨(A |> speed : ℝ)*killed A.generator i j,mul_nonneg (speed A).coe_nonneg (killed_nonneg _ A.off_diag i j)⟩
noncomputable def exit (i : I) : ℝ≥0:=⟨A.exitRate i,A.exitRate_nonneg i⟩
noncomputable def reset (i j : I) := exit A i*A.initial j

theorem silent_real (i j : I) : (silent A i j:ℝ)=(if i=j then (speed A:ℝ) else 0)+A.generator i j := by
  change (clock A.generator)*((1 : Matrix I I ℝ)+(clock A.generator)⁻¹ • A.generator) i j=_
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_add,←mul_assoc,
    mul_inv_cancel₀ (clock_pos _).ne',one_mul,mul_ite,mul_one,mul_zero]; rfl

theorem total (i : I) : (∑ j,silent A i j)+exit A i=speed A := by
  apply NNReal.eq
  change ((∑ j,silent A i j : ℝ≥0):ℝ)+A.exitRate i=(speed A:ℝ)
  simp only [NNReal.coe_sum,silent_real,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,Representation.exitRate]
  ring

theorem reset_sum (i : I) : ∑ j,reset A i j=exit A i := by
  simp only [reset,←Finset.mul_sum,A.normalized,mul_one]

theorem mean_pos : 0<meanGap A := by
  have some_pos : ∃ i,0<A.initial i := by
    by_contra! no
    have eq (i) := nonpos_iff_eq_zero.mp (no i)
    simpa [eq] using A.normalized
  obtain ⟨i,hi⟩:=some_pos
  exact Finset.sum_pos' (fun j _ => mul_nonneg (A.initial j).coe_nonneg (MPH1.life_positive A j).le)
    ⟨i,Finset.mem_univ _,mul_pos (NNReal.coe_pos.mpr hi) (MPH1.life_positive A i)⟩

noncomputable def frequency := (meanGap A)⁻¹

theorem phase_change (g : I → ℝ) (i : I) :
    ∑ j,((silent A i j:ℝ)+(reset A i j:ℝ))*(g j-g i)=((background A).G *ᵥ g) i := by
  have e : ∑ j, ((silent A i j:ℝ)+(reset A i j:ℝ))=(speed A:ℝ) := by
    exact_mod_cast (show ∑ j,(silent A i j+reset A i j)=speed A by rw [Finset.sum_add_distrib,reset_sum,total])
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,e]
  change _=∑ j,(A.generator i j+A.exitRate i*(A.initial j:ℝ))*g j
  have re (j) : (reset A i j:ℝ)=A.exitRate i*(A.initial j:ℝ):=rfl
  simp only [silent_real,re,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]; ring

theorem corrected_phase (i : I) :
    ∑ j,((silent A i j:ℝ)+(reset A i j:ℝ))*
      (frequency A*potential A j-frequency A*potential A i)=(exit A i:ℝ)-frequency A := by
  have h:=congrFun (potential_drift A) i
  simp_rw [←mul_sub, mul_left_comm _ (frequency A),←Finset.mul_sum,phase_change,h]
  change (meanGap A)⁻¹*(-1+meanGap A*A.exitRate i)=A.exitRate i-(meanGap A)⁻¹
  field_simp [(mean_pos A).ne']; ring

end LeanQueueingTheory.Queue.PhaseClock
