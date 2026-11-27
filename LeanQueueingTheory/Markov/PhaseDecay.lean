import LeanQueueingTheory.Markov.SubstochasticDecay
import LeanQueueingTheory.Markov.PhaseMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Exponential decay for finite phase-type generators

Uniformization converts the generator into a substochastic kernel. Its
weighted geometric bound becomes an exponential bound after summing over
the Poisson clock. No spectral diagonalization or irreducibility is needed.
-/
namespace LeanQueueingTheory.Markov.PhaseType
open Matrix NormedSpace MeasureTheory Filter Set
open scoped Topology Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def clock (G : Matrix I I ℝ) := 1 + ∑ i, |G i i|
noncomputable def killed (G : Matrix I I ℝ) := (1 : Matrix I I ℝ) + (clock G)⁻¹ • G

omit [DecidableEq I] in
theorem clock_pos (G : Matrix I I ℝ) : 0 < clock G := by unfold clock; positivity

theorem killed_nonneg (G : Matrix I I ℝ) (off : ∀ i j, i ≠ j → 0 ≤ G i j) (i j : I) : 0 ≤ killed G i j := by
  have hc := clock_pos G
  by_cases h : i=j
  · subst j
    have le := Finset.single_le_sum (fun k _ => abs_nonneg (G k k)) (Finset.mem_univ i)
    have hdiag : -clock G ≤ G i i := by unfold clock; linarith [neg_abs_le (G i i)]
    simp only [killed,Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul,← div_eq_inv_mul]
    have : -1 ≤ G i i / clock G := (le_div_iff₀ hc).mpr (by simpa using hdiag)
    linarith
  · simpa [killed,Matrix.one_apply,h] using mul_nonneg (inv_nonneg.mpr hc.le) (off i j h)

theorem killed_row (G : Matrix I I ℝ) (row : ∀ i, ∑ j, G i j ≤ 0) (i : I) : ∑ j, killed G i j ≤ 1 := by
  simp only [killed,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    Matrix.one_apply,Finset.sum_ite_eq,Finset.mem_univ,if_true,← Finset.mul_sum]
  linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (clock_pos G).le) (row i)]

theorem killed_unit (G : Matrix I I ℝ) (hu : IsUnit G) : IsUnit (1-killed G) := by
  have eq : 1-killed G = (-(clock G)⁻¹) • G := by simp [killed]
  rw [eq,Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (clock_pos G).ne')))
    (isUnit_iff_ne_zero.mp (G.isUnit_iff_isUnit_det.mp hu))

set_option backward.isDefEq.respectTransparency false in
theorem poisson_expansion (G : Matrix I I ℝ) (t : ℝ) :
    exp (t • G) = Real.exp (-(t*clock G)) • exp ((t*clock G) • killed G) := by
  let c := clock G
  have h : t • G = (-(t*c)) • (1 : Matrix I I ℝ) + (t*c) • killed G := by
    simp only [killed,smul_add,smul_smul,neg_smul,neg_add_cancel_left]
    rw [mul_assoc,show clock G * (clock G)⁻¹ = 1 from mul_inv_cancel₀ (clock_pos G).ne',mul_one]
  have com : Commute ((-(t*c)) • (1 : Matrix I I ℝ)) ((t*c) • killed G) :=
    ((Commute.one_left (killed G)).smul_left _).smul_right _
  have scalar (z : ℝ) : exp (z • (1 : Matrix I I ℝ)) = Real.exp z • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ] using
      (algebraMap_exp_comm (𝔸 := Matrix I I ℝ) z).symm
  rw [h,Matrix.exp_add_of_commute _ _ com,scalar,smul_mul_assoc,one_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem exp_entries (P : Matrix I I ℝ) (w : I → ℝ) {q : ℝ} (hn : ∀ i j, 0 ≤ P i j)
    (hq : 0 ≤ q) (hw : ∀ i, 1 ≤ w i) (hcon : ∀ i, (P *ᵥ w) i ≤ q*w i)
    {u : ℝ} (hu : 0 ≤ u) (i j : I) :
    0 ≤ exp (u • P) i j ∧ exp (u • P) i j ≤ w i * Real.exp (u*q) := by
  have expP := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) (u • P)) i) j
  simp only [smul_pow,Matrix.smul_apply,smul_eq_mul] at expP
  have entry : exp (u • P) i j = _ := expP.tsum_eq.symm
  rw [entry]
  have terms (n : ℕ) : 0 ≤ (n.factorial:ℝ)⁻¹*(u^n*(P^n) i j) :=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hu n) (Substochastic.power_nonneg P hn n i j))
  refine ⟨tsum_nonneg terms,?_⟩
  have expR := (exp_series_hasSum_exp' (𝕂 := ℝ) (u*q)).mul_left (w i)
  rw [Real.exp_eq_exp_ℝ,← expR.tsum_eq]
  apply Summable.tsum_le_tsum _ expP.summable expR.summable
  intro n
  simp only [smul_eq_mul,mul_pow]
  calc
    _ ≤ (n.factorial:ℝ)⁻¹*(u^n*(q^n*w i)) := by gcongr; exact Substochastic.power_bound P hn w hq hw hcon n i j
    _ = _ := by ring

/-- Every entry has a common exponential decay rate. The prefactor may
depend on the starting phase, and all entries are nonnegative. -/
theorem exponential_bound (G : Matrix I I ℝ) (off : ∀ i j, i≠j → 0 ≤ G i j)
    (row : ∀ i, ∑ j, G i j ≤ 0) (gu : IsUnit G) :
    ∃ (w : I → ℝ) (b : ℝ), 0 < b ∧ (∀ i, 1 ≤ w i) ∧ ∀ t, 0 ≤ t → ∀ i j,
      0 ≤ exp (t • G) i j ∧ exp (t • G) i j ≤ w i*Real.exp (-b*t) := by
  obtain ⟨w,q,hq,hlt,hw,hcon⟩ := Substochastic.weight (killed G) (killed_row G row) (killed_unit G gu)
  let c := clock G
  refine ⟨w,c*(1-q),mul_pos (clock_pos G) (sub_pos.mpr hlt),hw,?_⟩
  intro t ht i j
  have ⟨nn,le⟩ := exp_entries (killed G) w (killed_nonneg G off) hq hw hcon (mul_nonneg ht (clock_pos G).le) i j
  rw [poisson_expansion,Matrix.smul_apply,smul_eq_mul]
  refine ⟨mul_nonneg (Real.exp_pos _).le nn,?_⟩
  calc
    _ ≤ Real.exp (-(t*c))*(w i*Real.exp (t*c*q)) := mul_le_mul_of_nonneg_left le (Real.exp_pos _).le
    _ = w i*Real.exp (-(c*(1-q))*t) := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring

end LeanQueueingTheory.Markov.PhaseType
