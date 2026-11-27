import LeanQueueingTheory.Markov.IntegrableStationarity
import LeanQueueingTheory.Network.NodeTransfer

/-! # Passing from balanced nonnegative event rates to a countable continuous-time law

Self-events are retained in the row sum before subtracting it on the diagonal.
They disappear from the generator. The aggregate stationary intensity may be
finite even when individual rows have no common upper bound.
-/
namespace LeanQueueingTheory.Markov.StationaryRates
open MeasureTheory ProbabilityTheory Network.NodeTransfer CountableGenerator
open scoped ENNReal NNReal
variable (K : Rates ℕ) (rows : ∀ i,total K i≠∞)

noncomputable def q (i j : ℕ) := (K i j).toReal - if j=i then (total K i).toReal else 0

include rows
private theorem finite (i j : ℕ) : K i j≠∞ := ne_top_of_le_ne_top (rows i) (ENNReal.le_tsum j)

private theorem rowSum (i : ℕ) : HasSum (fun j => (K i j).toReal) (total K i).toReal := by
  have h := ENNReal.hasSum_toReal (f := K i) (rows i)
  rwa [← ENNReal.tsum_toReal_eq (finite K rows i)] at h

noncomputable def generator (rows : ∀ i,total K i≠∞) : CountableGenerator where
  Q := q K
  off i j h := by simp [q,Ne.symm h]
  row i := by
    have hh := (rowSum K rows i).sub (hasSum_ite_eq i (total K i).toReal)
    change HasSum (fun j => (K i j).toReal - if j=i then (total K i).toReal else 0) 0
    simpa only [Pi.sub_apply,sub_self] using hh

variable (π : Measure ℕ) [IsProbabilityMeasure π]
variable (flux : ∀ j,push (fun i => π {i}) K j=π {j}*total K j)
  (intensity : Summable (fun i => π.real {i}*(total K i).toReal))
include flux

private theorem weighted_col (j : ℕ) : HasSum (fun i => π.real {i}*(K i j).toReal) (π.real {j}*(total K j).toReal) := by
  have h : (∑' i,π {i}*K i j)≠∞ := (flux j).trans_ne (ENNReal.mul_ne_top (measure_ne_top _ _) (rows j))
  have sum := ENNReal.hasSum_toReal h
  rw [← ENNReal.tsum_toReal_eq (fun i : ℕ => ENNReal.mul_ne_top (measure_ne_top π {i}) (finite K rows i j))] at sum
  simpa only [show (∑' i,π {i}*K i j)=π {j}*total K j from flux j,ENNReal.toReal_mul,measureReal_def] using sum

theorem balance (j : ℕ) : HasSum (fun i => π.real {i}*q K i j) 0 := by
  have s := (weighted_col K rows π flux j).sub (hasSum_ite_eq j (π.real {j}*(total K j).toReal))
  rw [sub_self] at s; apply s.congr_fun; intro i
  by_cases h : i=j
  · subst i; simp [q,mul_sub]
  · simp [q,h,Ne.symm h]

omit flux [IsProbabilityMeasure π] in
private theorem abs_row (i : ℕ) :
    (∑' j,|π.real {i}*q K i j|)≤2*(π.real {i}*(total K i).toReal) ∧ Summable (fun j => |π.real {i}*q K i j|) := by
  let F := fun j => if j=i then π.real {i}*(total K i).toReal else 0
  have S := ((rowSum K rows i).mul_left (π.real {i})).add (hasSum_ite_eq i (π.real {i}*(total K i).toReal))
  have bound (j) : |π.real {i}*q K i j|≤π.real {i}*(K i j).toReal+F j := by
    by_cases h : i=j
    · subst j; simp only [q,if_true,mul_sub,F]
      simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg)] using
        abs_sub_le (π.real {i}*(K i i).toReal) 0 (π.real {i}*(total K i).toReal)
    · simp [q,F,Ne.symm h,abs_of_nonneg (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg)]
  have ss := S.summable.of_nonneg_of_le (fun _ => abs_nonneg _) bound
  exact ⟨(ss.tsum_le_tsum bound S.summable).trans_eq (S.tsum_eq.trans (two_mul _).symm),ss⟩

include intensity
theorem stationary (t : ℝ≥0) : ((generator K rows).transition t).Invariant π := by
  apply (generator K rows).invariant_of_finite_rate π _ (balance K rows π flux) t
  apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
  exact ⟨fun i => (abs_row K rows π i).2,(intensity.mul_left 2).of_nonneg_of_le
    (fun _ => tsum_nonneg (fun _ => abs_nonneg _)) (fun i => (abs_row K rows π i).1)⟩

end LeanQueueingTheory.Markov.StationaryRates
