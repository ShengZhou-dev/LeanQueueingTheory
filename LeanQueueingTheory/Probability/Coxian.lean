import LeanQueueingTheory.Probability.Erlang

/-! # Finite Coxian lifetimes
After each stage a Bernoulli decision determines whether the next stage is
visited. The terminal stage always exits. Conditional on the exit stage, the
lifetime is the sum of independent exponentials with the visited prefix rates.
The resulting CDF is a mixture of prefix CDFs. -/
namespace LeanQueueingTheory.Probability.Coxian
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
private def cont (p : unitInterval) : ℝ≥0 := ⟨p, p.2.1⟩
private theorem cont_le_one (p : unitInterval) : cont p ≤ 1 := p.2.2

/-- There are n continuation decisions and n+1 possible exit stages. -/
noncomputable def exitWeight : (n : ℕ) → (Fin n → unitInterval) → Fin (n+1) → ℝ≥0
  | 0, _ => fun _ => 1
  | n+1, q => Fin.cons (1 - cont (q 0))
      (fun j => cont (q 0) * exitWeight n (fun i => q i.succ) j)

theorem exitWeight_sum (n : ℕ) (q : Fin n → unitInterval) : ∑ j, exitWeight n q j = 1 := by
  induction n with
  | zero => simp [exitWeight]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [exitWeight, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih, mul_one]
    exact tsub_add_cancel_of_le (cont_le_one _)

structure Parameters (n : ℕ) where
  stage : Erlang.Parameters (Fin (n+1))
  continuation : Fin n → unitInterval

variable {n : ℕ} (p : Parameters n)

def stagePrefix (j : Fin (n+1)) : Erlang.Parameters (Fin (j.val+1)) where
  rate i := p.stage.rate ⟨i.val, i.isLt.trans_le j.isLt⟩
  rate_pos _ := p.stage.rate_pos _

noncomputable def law : Measure ℝ := ∑ j, (exitWeight n p.continuation j : ℝ≥0∞) • Erlang.law (stagePrefix p j)

instance : IsProbabilityMeasure (law p) where
  measure_univ := by simp [law, Measure.finsetSum_apply, ← ENNReal.ofNNReal_finsetSum, exitWeight_sum]

theorem cdf_eq (t : ℝ) : cdf (law p) t =
    ∑ j, (exitWeight n p.continuation j : ℝ) * cdf (Erlang.law (stagePrefix p j)) t := by
  rw [cdf_eq_real]
  simp only [cdf_eq_real]
  simp only [law, measureReal_def, Measure.finsetSum_apply]
  rw [ENNReal.toReal_sum]
  · simp [Measure.smul_apply, ENNReal.toReal_mul]
  · intro j _
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)

theorem mean : ∫ x : ℝ, x ∂law p =
    ∑ j, (exitWeight n p.continuation j : ℝ) * ∑ i, 1 / (stagePrefix p j).rate i := by
  rw [law, integral_finsetSum_measure]
  · simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, Erlang.mean]
  · intro j _
    exact ((Erlang.memLp_two (stagePrefix p j)).integrable (by norm_num)).smul_measure (by simp)

theorem variance_eq :
    variance (fun x : ℝ => x) (law p) =
      (∑ j, (exitWeight n p.continuation j : ℝ) *
        ((∑ i, 1 / (stagePrefix p j).rate i ^ 2) + (∑ i, 1 / (stagePrefix p j).rate i)^2))
      - (∫ x : ℝ, x ∂law p)^2 := by
  have hi (j : Fin (n+1)) : Integrable (fun x : ℝ => x^2) (Erlang.law (stagePrefix p j)) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mp (Erlang.memLp_two _)
  have hh (j : Fin (n+1)) : Integrable (fun x : ℝ => x^2)
      ((exitWeight n p.continuation j : ℝ≥0∞) • Erlang.law (stagePrefix p j)) :=
    (hi j).smul_measure (by simp)
  have h2 : MemLp (fun x : ℝ => x) 2 (law p) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    rw [law, integrable_finsetSum_measure]
    exact fun j _ => hh j
  rw [variance_eq_sub h2]
  congr 1
  change (∫ x : ℝ, x^2 ∂law p) = _
  rw [law, integral_finsetSum_measure (fun j _ => hh j)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  congr 1
  have hv := variance_eq_sub (Erlang.memLp_two (stagePrefix p j))
  rw [Erlang.variance_eq, Erlang.mean] at hv
  simp only [Pi.pow_apply] at hv
  linarith

/-- Branch model from the course diagram. Selecting branch j runs j+1
serial independent exponential phases with that branch's own rates. -/
structure Branches (n : ℕ) where
  weight : Fin (n+1) → ℝ≥0
  normalized : ∑ j, weight j = 1
  stages : (j : Fin (n+1)) → Erlang.Parameters (Fin (j.val+1))

namespace Branches
variable (b : Branches n)

noncomputable def joint : Measure (Fin (n+1) × ℝ) :=
  ∑ j, (b.weight j : ℝ≥0∞) • (Measure.dirac j).prod (Erlang.law (b.stages j))

instance : IsProbabilityMeasure b.joint where
  measure_univ := by simp [joint, Measure.finsetSum_apply, ← ENNReal.ofNNReal_finsetSum, b.normalized]

noncomputable def lifetime := b.joint.map Prod.snd

instance : IsProbabilityMeasure b.lifetime := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

theorem selected (j : Fin (n+1)) (D : Set ℝ) :
    b.joint ({j} ×ˢ D) = b.weight j * Erlang.law (b.stages j) D := by
  classical
  simp [joint, Measure.finsetSum_apply, Measure.prod_prod, Measure.smul_apply, Measure.dirac_apply',
    Set.indicator]

theorem marginal : b.lifetime = ∑ j, (b.weight j : ℝ≥0∞) • Erlang.law (b.stages j) := by
  ext D hD
  rw [lifetime, Measure.map_apply measurable_snd hD]
  have he : Prod.snd ⁻¹' D = (Set.univ : Set (Fin (n+1))) ×ˢ D := Set.univ_prod.symm
  simp [he, joint, Measure.finsetSum_apply, Measure.smul_apply, Measure.prod_prod]

/-- Corrected (2.2.23), including unequal rates within and between branches. -/
theorem corrected_cdf (t : ℝ) : cdf b.lifetime t =
    ∑ j, (b.weight j : ℝ) * cdf (Erlang.law (b.stages j)) t := by
  rw [cdf_eq_real]
  simp only [cdf_eq_real, measureReal_def, marginal, Measure.finsetSum_apply,
    Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))]
  simp [ENNReal.toReal_mul]

theorem mean_lifetime : ∫ x : ℝ, x ∂b.lifetime =
    ∑ j, (b.weight j : ℝ) * ∑ i, 1 / (b.stages j).rate i := by
  rw [marginal, integral_finsetSum_measure]
  · simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, Erlang.mean]
  · intro j _
    exact ((Erlang.memLp_two (b.stages j)).integrable (by norm_num)).smul_measure (by simp)

end Branches

/-- The sequential-phase model is the shared-prefix instance of the branch model. -/
noncomputable def asBranches (p : Parameters n) : Branches n where
  weight := exitWeight n p.continuation
  normalized := exitWeight_sum _ _
  stages := stagePrefix p

theorem stopped_eq_branches : law p = (asBranches p).lifetime := ((asBranches p).marginal).symm

/-- With one phase and unit exit weight, the printed right hand side of
(2.2.23) gives one at zero, whereas the exponential CDF gives zero. -/
theorem printed_one_phase_at_zero {r : ℝ} (hr : 0 < r) :
    cdf (expMeasure r) 0 ≠ 1 - 1 * (1 - Real.exp (-(r * 0))) := by
  rw [cdf_expMeasure_eq hr]
  norm_num

end LeanQueueingTheory.Probability.Coxian
