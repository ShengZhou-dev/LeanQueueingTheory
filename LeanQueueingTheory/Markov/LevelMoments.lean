import LeanQueueingTheory.Markov.LevelStability
import LeanQueueingTheory.Markov.CycleRewards
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Polynomial moments under a negative corrected level drift -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Strip
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {J I L : Type*} [Fintype J] [Fintype I] [Nonempty I] [Fintype L]
  [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)] (Q : Strip J I L)

def tailIndex : StripState J I → ℕ := Sum.elim (fun _ => 0) Prod.fst

theorem level_moments {δ : ℝ} (g : I → ℝ) (eg : ∀ i,(∑ l,(Q.mark i l:ℝ)*Q.shift g i l)=δ) (neg : δ<0)
    (o : StripState J I) (to_o : ∀ x,Q.events.Reaches x o)
    (π : Measure (StripState J I)) [IsProbabilityMeasure π] (inv : Q.events.kernel.Invariant π) (d : ℕ) :
    Integrable (fun x : StripState J I => (tailIndex x:ℝ)^d) π := by
  obtain ⟨ν,θ,M,hθ,prob,stat,bound⟩:=Q.exponential_stationary g eg neg
  let :=prob
  rw [invariant_unique_of_meet Q.events.kernel ν π stat inv
    (fun x y => ⟨o,Q.events.clock_path (to_o x),Q.events.clock_path (to_o y)⟩)] at bound
  let q:=Real.exp (-θ)
  have hq : ‖q‖<1 := by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]; linarith
  let b (i : I):=(M:ℝ)*Real.exp (-(θ*g i))
  have series:= (summable_pow_mul_geometric_of_norm_lt_one d hq).mul_of_nonneg ((hasSum_fintype b).summable)
    (fun _ => by dsimp [q]; positivity) (fun _ => by dsimp [b]; positivity)
  rw [←Measure.sum_smul_dirac π]
  apply (integrable_sum_dirac_iff (fun x => measure_ne_top π {x})).mpr
  apply Summable.sum _ (hasSum_fintype _).summable
  apply series.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
  rintro ⟨n,i⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  apply (mul_le_mul_of_nonneg_right (bound (.inr (n,i))) (pow_nonneg (Nat.cast_nonneg _) d)).trans_eq
  change (M:ℝ)/Real.exp (θ*((n:ℝ)+g i))*(n:ℝ)^d=(((n:ℝ)^d)*q^n)*b i
  have factor : (Real.exp (θ*((n:ℝ)+g i)))⁻¹=q^n*Real.exp (-(θ*g i)) := by
    rw [←Real.exp_neg]
    dsimp only [q]
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1; ring
  rw [div_eq_mul_inv,factor]; dsimp only [b]; ring

end LeanQueueingTheory.Markov.QuasiBirthDeath.Strip
