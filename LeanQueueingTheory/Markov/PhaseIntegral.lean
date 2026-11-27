import LeanQueueingTheory.Markov.PhaseDecay
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Integrability, decay and resolvents for finite PH models -/
namespace LeanQueueingTheory.Markov.PhaseType
open Matrix NormedSpace MeasureTheory Filter Set
open scoped Topology Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option backward.isDefEq.respectTransparency false

theorem weighted_transience (G : Matrix I I ℝ) {w : I → ℝ} {b : ℝ} (hb : 0 < b)
    (bound : ∀ t, 0 ≤ t → ∀ i j, 0 ≤ exp (t • G) i j ∧ exp (t • G) i j ≤ w i * Real.exp (-b*t))
    (k : ℕ) :
    IntegrableOn (weighted G k) (Ioi 0) ∧ Tendsto (weighted G k) atTop (𝓝 0) := by
  let f := weighted G k
  let H := fun i t => w i*(t^k*Real.exp (-b*t))
  have hcmp {t : ℝ} (ht : 0 ≤ t) (i j : I) : 0 ≤ f t i j ∧ f t i j ≤ H i t := by
    obtain ⟨nn,le⟩ := bound t ht i j
    change 0 ≤ t^k * _ ∧ t^k * _ ≤ w i*(t^k*_)
    rw [mul_left_comm (w i)]
    exact ⟨mul_nonneg (pow_nonneg ht k) nn,mul_le_mul_of_nonneg_left le (pow_nonneg ht k)⟩
  have hint (i : I) : IntegrableOn (H i) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k:ℝ)) (p := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) zero_lt_one hb
    simpa only [H,IntegrableOn,Real.rpow_natCast,Real.rpow_one] using h.const_mul (w i)
  have fcont : Continuous f := by
    apply Continuous.smul (continuous_pow k)
    exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) G t).continuousAt
  have entry (i j : I) : IntegrableOn (fun t => f t i j) (Ioi 0) := by
    apply (hint i).mono' (fcont.matrix_elem i j).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hcmp ht.le i j).1] using (hcmp ht.le i j).2
  constructor
  · have reassemble : f = fun t => ∑ i, ∑ j, f t i j • (Matrix.single i j 1 : Matrix I I ℝ) := by
      funext t
      simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using matrix_eq_sum_single (f t)
    change IntegrableOn f (Ioi 0)
    rw [reassemble]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (entry i j).smul_const _))
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have lim : Tendsto (H i) atTop (𝓝 0) := by
      simpa only [H,Real.rpow_natCast,mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).const_mul (w i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => (hcmp ht i j).1)
      ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => (hcmp ht i j).2)

noncomputable def shifted (G : Matrix I I ℝ) (s : ℝ) := G-s • 1

set_option backward.isDefEq.respectTransparency false in
theorem shifted_exp (G : Matrix I I ℝ) (s t : ℝ) :
    exp (t • shifted G s) = Real.exp (-s*t) • exp (t • G) := by
  have h : t • shifted G s = (-s*t) • (1 : Matrix I I ℝ) + t • G := by
    rw [shifted,smul_sub,smul_smul,neg_mul,neg_smul,mul_comm s t,sub_eq_add_neg,add_comm]
  have com : Commute ((-s*t) • (1 : Matrix I I ℝ)) (t • G) := ((Commute.one_left G).smul_left _).smul_right _
  have scalar (z : ℝ) : exp (z • (1 : Matrix I I ℝ)) = Real.exp z • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ] using
      (algebraMap_exp_comm (𝔸 := Matrix I I ℝ) z).symm
  rw [h,Matrix.exp_add_of_commute _ _ com,scalar,smul_mul_assoc,one_mul]

theorem Representation.integrable_decay (R : Representation I) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    IntegrableOn (weighted (shifted R.generator s) k) (Ioi 0) ∧
      Tendsto (weighted (shifted R.generator s) k) atTop (𝓝 0) := by
  obtain ⟨w,b,hb,_,bound⟩ := exponential_bound _ R.off_diag R.row_sum R.nonsingular
  apply weighted_transience _ hb (w := w) _ k
  intro t ht i j
  rw [shifted_exp,Matrix.smul_apply,smul_eq_mul]
  obtain ⟨nn,le⟩ := bound t ht i j
  refine ⟨mul_nonneg (Real.exp_pos _).le nn,(mul_le_of_le_one_left nn ?_).trans le⟩
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht)

theorem Representation.resolvent_unit (R : Representation I) {s : ℝ} (hs : 0 ≤ s) :
    IsUnit (-(shifted R.generator s)) := by
  let G := shifted R.generator s
  have H := R.integrable_decay hs 0
  have id : kernelMoment G 0 * (-G) = 1 := by
    simpa only [weighted,pow_zero,one_smul,Nat.cast_zero,zero_smul,exp_zero,zero_add] using
      moment_balance G 0 H.1 H.1 H.2
  exact IsUnit.of_mul_eq_one_right _ id

theorem Representation.kernel_moments (R : Representation I) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    kernelMoment (shifted R.generator s) k =
      (k.factorial:ℝ) • (-(shifted R.generator s))⁻¹^(k+1) := by
  apply moment_formula
  · exact Matrix.mul_nonsing_inv _ ((-(shifted R.generator s)).isUnit_iff_isUnit_det.mp (R.resolvent_unit hs))
  · exact fun n => (R.integrable_decay hs n).1
  · exact fun n => (R.integrable_decay hs n).2

end LeanQueueingTheory.Markov.PhaseType
