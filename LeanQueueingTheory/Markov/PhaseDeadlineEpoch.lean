import LeanQueueingTheory.Markov.PhaseDeadlineKernel
import LeanQueueingTheory.ContinuousTime.Epochs

/-! # Sampling the deadline survival probability at actual renewal epochs -/
namespace LeanQueueingTheory.Markov.PhaseType.Deadline
open Matrix NormedSpace MeasureTheory ProbabilityTheory Set ContinuousTime.Renewal
open scoped MeasureTheory Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (R : Representation I) (S : Representation J)

theorem epoch_support (n : ℕ) : ∀ᵐ t ∂epochLaw R.lifetime n, 0 ≤ t := by
  induction n with
  | zero => exact R.lifetime_supported
  | succ n ih =>
    change ∀ᵐ t ∂(R.lifetime.prod (epochLaw R.lifetime n)).map (fun p => p.1+p.2), 0 ≤ t
    rw [ae_map_iff (by fun_prop) measurableSet_Ici]
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae R.lifetime_supported,measurePreserving_snd.quasiMeasurePreserving.ae ih] with p hp hq
    exact add_nonneg hp hq

theorem epoch_kernel (n : ℕ) (j l : J) :
    (∫ t, exp (t • S.generator) j l ∂epochLaw R.lifetime n) = ((gapStep R S)^(n+1)) j l := by
  induction n generalizing j l with
  | zero => simp [epochLaw,gapStep]
  | succ n ih =>
    let μ := R.lifetime
    let ν := epochLaw R.lifetime n
    have hm : Continuous (fun t : ℝ => exp (t • S.generator) j l) :=
      (continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) S.generator t).continuousAt)).matrix_elem j l
    have hi (k : J) : Integrable (fun p : ℝ×ℝ => exp (p.1 • S.generator) j k * exp (p.2 • S.generator) k l) (μ.prod ν) :=
      (exp_integrable_law S R.lifetime_supported j k).mul_prod (exp_integrable_law S (epoch_support R n) k l)
    change (∫ t, exp (t • S.generator) j l ∂(μ.prod ν).map (fun p => p.1+p.2)) = _
    rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
    have eq (p : ℝ × ℝ) : exp ((p.1+p.2) • S.generator) j l =
        ∑ k, exp (p.1 • S.generator) j k * exp (p.2 • S.generator) k l := by
      rw [add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl S.generator).smul_left _).smul_right _),Matrix.mul_apply]
    simp_rw [eq]
    rw [integral_finsetSum _ (fun k _ => hi k),pow_succ',Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_prod_mul (fun t : ℝ => exp (t • S.generator) j k) (fun t : ℝ => exp (t • S.generator) k l)]
    exact congrArg (_ * ·) (ih k l)

theorem cdf_countModel (n : ℕ) :
    (countModel R S).pmf.toMeasure.real (Iic n) =
      1-(∫ t, S.survival t ∂epochLaw R.lifetime n) := by
  let D := countModel R S
  have tail (m : ℕ) : (∑ k ∈ Finset.range (m+1), D.mass k) =
      1-∑ q, (start R S ᵥ* (L R S)^(m+1)) q := by
    induction m with
    | zero => simp [DiscretePH.mass,DiscretePH.atom,D,countModel]
    | succ m ih =>
      rw [Finset.sum_range_succ,ih]
      change _ + D.initial ⬝ᵥ (D.step^m *ᵥ D.exit) = _
      rw [D.exit_eq,mulVec_mulVec,dotProduct_mulVec,Matrix.mul_sub,Matrix.mul_one,←pow_succ,vecMul_sub]
      change _ + ((start R S ᵥ* L R S ᵥ* (L R S)^m - start R S ᵥ* L R S ᵥ* (L R S)^(m+1)) ⬝ᵥ (fun _ => 1)) = _
      rw [vecMul_vecMul,vecMul_vecMul,← pow_succ',← pow_succ']
      simp only [dotProduct,Pi.sub_apply,mul_one,Finset.sum_sub_distrib]
      ring
  have eq : (↑(Finset.range (n+1)) : Set ℕ) = Iic n := by ext k; simp
  rw [←eq,←sum_measureReal_singleton]
  have h (k : ℕ) : D.pmf.toMeasure.real {k} = D.mass k := by
    rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (D.mass_nonneg _)
  change (∑ k ∈ Finset.range (n+1), D.pmf.toMeasure.real {k}) = _
  simp_rw [h]
  rw [tail]
  congr 1
  change (∑ q, (row R (fun j => (S.initial j:ℝ)) ᵥ* (L R S)^(n+1)) q) = _
  rw [renewal_power,Fintype.sum_prod_type]
  simp only [row,← Finset.mul_sum]
  rw [← Finset.sum_mul,show (∑ i, (R.initial i:ℝ)) = 1 by exact_mod_cast R.normalized,one_mul]
  have hi (j : J) := integrable_finsetSum Finset.univ (fun l _ => exp_integrable_law S (epoch_support R n) j l)
  unfold Representation.survival
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (S.initial j:ℝ))]
  simp_rw [integral_const_mul,integral_finsetSum _ (fun l _ => exp_integrable_law S (epoch_support R n) _ l),epoch_kernel]
  simp only [vecMul,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]

end LeanQueueingTheory.Markov.PhaseType.Deadline
