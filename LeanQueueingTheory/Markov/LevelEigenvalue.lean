import LeanQueueingTheory.Markov.LevelResolvent
import Mathlib.Analysis.Complex.Basic

/-! # The rate matrix has all eigenvalues strictly inside the unit circle -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Green
open Matrix Filter
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem eigenvalue_lt_one (R : Matrix I I ℝ) (sum : Summable (fun n : ℕ => R^n))
    (z : ℂ) (v : I → ℂ) (nz : v≠0)
    (eigen : (R.map Complex.ofReal) *ᵥ v=z • v) : ‖z‖<1 := by
  obtain ⟨i,ne⟩ : ∃ i,v i≠0 := by simpa only [ne_eq,funext_iff,Pi.zero_apply,not_forall] using nz
  have powers (n : ℕ) : (R.map Complex.ofReal)^n *ᵥ v=z^n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',←mulVec_mulVec,ih,mulVec_smul,eigen,smul_smul,pow_succ]
  have lim (j : I) : Tendsto (fun n : ℕ => (((R^n) i j:ℝ):ℂ)*v j) atTop (𝓝 0) := by
    have l:=(Pi.summable.mp (Pi.summable.mp sum i) j).tendsto_atTop_zero
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp l).mul_const (v j)
  have l := tendsto_finsetSum Finset.univ (fun j _ => lim j)
  have val (n : ℕ) : ∑ j,(((R^n) i j:ℝ):ℂ)*v j=z^n*v i := by
    have q:=(congrFun (powers n) i)
    have map : (R.map Complex.ofReal)^n=(R^n).map Complex.ofReal :=
      (map_pow ((Complex.ofRealHom.mapMatrix : Matrix I I ℝ →+* Matrix I I ℂ)) R n).symm
    rw [map] at q; exact q
  simp only [val,Finset.sum_const_zero] at l
  by_contra! high
  have le (n : ℕ) : ‖v i‖≤‖z^n*v i‖ := by
    rw [norm_mul,norm_pow]; exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ high)
  have hz:=le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := ‖v i‖)) l.norm le
  exact (norm_pos_iff.mpr ne).not_ge (by simpa only [norm_zero] using hz)

end LeanQueueingTheory.Markov.QuasiBirthDeath.Green
