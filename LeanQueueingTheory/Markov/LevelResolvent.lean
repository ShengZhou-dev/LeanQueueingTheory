import LeanQueueingTheory.Markov.LevelStationary
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix

/-! # Finiteness and normalization of the matrix-geometric stationary law -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Green
open Matrix MarkedEpochs
open scoped ENNReal
variable {I J K : Type*} [Fintype I] [DecidableEq I]
noncomputable def real (A : Mat J K) : Matrix J K ℝ:=fun i j => (A i j).toReal

omit [DecidableEq I] in
theorem real_mul (A : Mat J I) (B : Mat I K) (a : ∀ i j,A i j≠⊤) (b : ∀ i j,B i j≠⊤) :
    real (A*B)=real A*real B := by
  ext i j; simp only [real,Matrix.mul_apply,ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (a i k) (b k j)),ENNReal.toReal_mul]

theorem real_power (R : Mat I I) (f : ∀ (n : ℕ) i j,(R^n) i j≠⊤) (n : ℕ) : real (R^n)=(real R)^n := by
  induction n with
  | zero =>
    ext i j; simp only [pow_zero,real,Matrix.one_apply]; split <;> simp
  | succ n ih => rw [pow_succ,real_mul _ _ (f n) (by simpa only [pow_one] using f 1),ih,pow_succ]

namespace Blocks
variable [Fintype J] (Q : Blocks J I)
variable {p : PMF (State J I)} {R : Mat I I} (pos : ∀ i,0<p (.inr (0,i)))
  (geo : ∀ n,layer p n=layer p 0*R^n)
include pos geo

omit [Fintype J] in
theorem finite_series (i j : I) : (∑' n : ℕ,(R^n) i j)≠⊤ := by
  have bound (n : ℕ) : p (.inr (0,i))*(R^n) i j≤p (.inr (n,j)) := by
    have e:=congrArg (fun A : Mat Unit I => A () j) (geo n)
    exact (Finset.single_le_sum (f := fun k => p (.inr (0,k))*(R^n) k j) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_eq e.symm
  have inj : Function.Injective (fun n : ℕ => (Sum.inr (n,j):State J I)) := by intro m n eq; exact congrArg Prod.fst (Sum.inr.inj eq)
  have le:=(ENNReal.tsum_le_tsum bound).trans ((ENNReal.tsum_comp_le_tsum_of_injective inj p).trans_eq p.tsum_coe)
  rw [ENNReal.tsum_mul_left] at le
  intro inf; rw [inf,ENNReal.mul_top (pos i).ne'] at le; exact ENNReal.one_lt_top.not_ge le

omit [Fintype J] in
theorem real_resolvent : HasSum (fun n : ℕ => (real R)^n) (1-real R)⁻¹ := by
  have f (n : ℕ) (i j : I) : (R^n) i j≠⊤ := ((ENNReal.le_tsum n).trans_lt (finite_series pos geo i j).lt_top).ne
  have sm : Summable (fun n : ℕ => (real R)^n) := by
    apply Pi.summable.mpr; intro i; apply Pi.summable.mpr; intro j
    simp_rw [←real_power R f]
    exact ENNReal.summable_toReal (finite_series pos geo i j)
  have hu : IsUnit (1-real R):=IsUnit.of_mul_eq_one_right _ sm.tsum_pow_mul_one_sub
  have e:=congrArg (·*(1-real R)⁻¹) sm.tsum_pow_mul_one_sub
  rw [mul_assoc,mul_nonsing_inv _ ((1-real R).isUnit_iff_isUnit_det.mp hu),mul_one,one_mul] at e
  exact e ▸ sm.hasSum

theorem normalization : (∑ j : J,(p (.inl j)).toReal)+
    (∑ j : I,(real (layer p 0)*(1-real R)⁻¹) () j)=1 := by
  have f (n : ℕ) (i j : I) : (R^n) i j≠⊤ := ((ENNReal.le_tsum n).trans_lt (finite_series pos geo i j).lt_top).ne
  have res:=real_resolvent pos geo
  have series (j : I) : HasSum (fun n : ℕ => (p (.inr (n,j))).toReal) ((real (layer p 0)*(1-real R)⁻¹) () j) := by
    have term (k : I) := (Pi.hasSum.mp (Pi.hasSum.mp res k) j).mul_left ((p (.inr (0,k))).toReal)
    have sum:=hasSum_sum (s := Finset.univ) (fun k _ => term k)
    apply sum.congr_fun
    intro n
    have e:=congrArg (fun A : Mat Unit I => real A () j) (geo n)
    rw [real_mul (layer p 0) (R^n) (fun _ k => (p.apply_lt_top _).ne) (f n),real_power R f] at e
    exact e
  have total:=p.tsum_coe
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,ENNReal.tsum_prod',ENNReal.tsum_comm] at total
  have e:=congrArg ENNReal.toReal total
  simp only [tsum_fintype] at e
  have tail (j : I) : (∑' n : ℕ,p (.inr (n,j)))≠⊤ := (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ => (Sum.inr (n,j):State J I)) (fun _ _ h => congrArg Prod.fst (Sum.inr.inj h)) p).trans_lt (p.tsum_coe ▸ ENNReal.one_lt_top) |>.ne
  rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr (fun i _ => (p.apply_lt_top _).ne)) (ENNReal.sum_ne_top.mpr (fun i _ => tail i)),
    ENNReal.toReal_sum (fun i _ => (p.apply_lt_top _).ne),ENNReal.toReal_sum (fun i _ => tail i),ENNReal.toReal_one] at e
  have value (j : I) : (∑' n : ℕ,p (.inr (n,j))).toReal=(real (layer p 0)*(1-real R)⁻¹) () j :=
    (ENNReal.tsum_toReal_eq (fun n : ℕ => (p.apply_lt_top (.inr (n,j))).ne)).trans (series j).tsum_eq
  simpa only [value] using e

end Blocks
end LeanQueueingTheory.Markov.QuasiBirthDeath.Green
