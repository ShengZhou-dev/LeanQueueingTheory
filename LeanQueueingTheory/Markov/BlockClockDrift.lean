import LeanQueueingTheory.Markov.BlockClock

/-! # Evaluating the high-layer drift directly in physical intensities -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
open scoped NNReal
variable {J I : Type*} [Fintype J] [Fintype I] (B : BlockClock J I)

theorem weighted_bulk (i : I) (f : Label J I → ℝ) :
    (B.speed:ℝ)*(∑ l,(B.strip.mark i l:ℝ)*f l)=
      (∑ k,(B.up i k:ℝ)*f (.inr (0,k)))+(∑ k,(B.stay i k:ℝ)*f (.inr (1,k)))+
      ∑ k,(B.down i k:ℝ)*f (.inr (2,k)) := by
  have term (l : Label J I) : (B.speed:ℝ)*((B.strip.mark i l:ℝ)*f l)=(B.intensity (.inr (1,i)) l:ℝ)*f l := by
    change _*((((B.intensity (.inr (1,i)) l/B.speed:ℝ≥0):ℝ))*f l)=_
    rw [NNReal.coe_div,←mul_assoc,mul_comm (B.speed:ℝ),div_mul_cancel₀ _ (NNReal.coe_pos.mpr B.positive).ne']
  rw [Finset.mul_sum]
  simp only [term]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_three,
    intensity,NNReal.coe_zero,zero_mul,Finset.sum_const_zero,zero_add,bulk,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

theorem shift_bulk (i : I) (g : I → ℝ) : (B.speed:ℝ)*(∑ l,(B.strip.mark i l:ℝ)*B.strip.shift g i l)=
    (∑ k,(B.up i k:ℝ)*(1+g k-g i))+(∑ k,(B.stay i k:ℝ)*(g k-g i))+
    ∑ k,(B.down i k:ℝ)*(-1+g k-g i) := by
  rw [B.weighted_bulk]
  simp [Strip.shift,strip,changeLevel,nextPhase]

end LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
