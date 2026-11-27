import LeanQueueingTheory.Markov.BatchMarkovBlocks

/-! # Forward and backward equations for the observed count and phase -/
namespace LeanQueueingTheory.Markov.BatchMarkov
open MeasureTheory ProbabilityTheory Matrix NormedSpace Set PhaseType
open scoped ENNReal NNReal Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I] (B : BatchMarkov I)

theorem ph_symbol (R : PhaseType.Representation I) (z : ℝ≥0) (i j : I) :
    (ofPH R).symbol z i j = R.generator i j + (z:ℝ) * R.restart i j := by
  simp [symbol,ofPH,mul_ite]

/-- Block entries give the convolution over all intermediate recorded counts. -/
theorem strip_entries {K : ℕ} (x y : Strip K I) :
    B.stripGenerator K x y =
      if x.1=y.1 then B.silent x.2 y.2
      else if x.1<y.1 then B.batch (y.1.val-x.1.val-1) x.2 y.2 else 0 := by
  rcases x with ⟨a,i⟩; rcases y with ⟨b,j⟩
  change _ = if a=b then B.silent i j else if a<b then B.batch _ i j else 0
  by_cases e : a=b
  · subst b
    simp [stripGenerator,stripStep,weight,killed,Matrix.one_apply,speed]
    change (clock B.silent)*((clock B.silent)⁻¹*B.silent i j)=_
    field_simp [(clock_pos B.silent).ne']
  · have n : (a,i)≠(b,j) := fun h => e (congrArg Prod.fst h)
    by_cases lt : a<b
    · have d : b.val-a.val=(b.val-a.val-1)+1 := by have : a.val < b.val := lt; omega
      simp only [stripGenerator,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,stripStep,
        if_pos (le_of_lt lt),Matrix.one_apply,if_neg n,sub_zero,if_neg e,if_pos lt]
      rw [d,weight,←mul_assoc,mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr B.speed_pos.ne'),one_mul]
      congr 3
    · simp [stripGenerator,stripStep,e,n,lt,show ¬a≤b from fun h => lt (lt_of_le_of_ne h e)]

variable [MeasurableSpace I] [MeasurableSingletonClass I]

noncomputable def block (K : ℕ) (t : ℝ) : Matrix (Strip K I) (Strip K I) ℝ :=
  fun x y => (Uniformization.transition B.kernel B.speed t.toNNReal (embed x)).real {embed y}

theorem block_eq (K : ℕ) {t : ℝ} (ht : 0≤t) : B.block K t = exp (t • B.stripGenerator K) := by
  ext x y
  simpa only [block,Real.coe_toNNReal _ ht] using B.count_phase_probability t.toNNReal x y

theorem block_equations (K : ℕ) {t : ℝ} (ht : 0≤t) :
    HasDerivWithinAt (B.block K) (B.block K t * B.stripGenerator K) (Ici 0) t ∧
    HasDerivWithinAt (B.block K) (B.stripGenerator K * B.block K t) (Ici 0) t := by
  rw [B.block_eq K ht]
  exact ⟨(hasDerivAt_exp_smul_const (B.stripGenerator K) t).hasDerivWithinAt.congr_of_mem
    (fun _ h => B.block_eq K h) ht,
    (hasDerivAt_exp_smul_const' (B.stripGenerator K) t).hasDerivWithinAt.congr_of_mem
    (fun _ h => B.block_eq K h) ht⟩

noncomputable def pgf (z : ℝ≥0) (t : ℝ) : Matrix I I ℝ := fun i j =>
  (∫⁻ y, (z:ℝ≥0∞)^y.1*(if y.2=j then 1 else 0) ∂Uniformization.transition B.kernel B.speed t.toNNReal (0,i)).toReal

theorem pgf_eq (z : ℝ≥0) (hz : z≤1) {t : ℝ} (ht : 0≤t) : B.pgf z t = exp (t • B.symbol z) := by
  ext i j
  simpa only [pgf,Real.coe_toNNReal _ ht] using B.matrix_pgf z hz t.toNNReal i j

theorem pgf_equations (z : ℝ≥0) (hz : z≤1) {t : ℝ} (ht : 0≤t) :
    HasDerivWithinAt (B.pgf z) (B.pgf z t * B.symbol z) (Ici 0) t ∧
    HasDerivWithinAt (B.pgf z) (B.symbol z * B.pgf z t) (Ici 0) t := by
  rw [B.pgf_eq z hz ht]
  exact ⟨(hasDerivAt_exp_smul_const (B.symbol z) t).hasDerivWithinAt.congr_of_mem
    (fun _ h => B.pgf_eq z hz h) ht,
    (hasDerivAt_exp_smul_const' (B.symbol z) t).hasDerivWithinAt.congr_of_mem
    (fun _ h => B.pgf_eq z hz h) ht⟩

/-- Equation (7.2.6), as printed with a derivative in z, fails at zero elapsed time. -/
theorem printed_pgf_variable :
    deriv (fun z : ℝ => Real.exp ((z-1)*0)) 0 ≠ ((0:ℝ)-1)*Real.exp ((0-1)*0) := by
  simp

theorem printed_poisson_denominator :
    (Probability.Poisson.countLaw 1 1).real {3} ≠ Real.exp (-1)/3 := by
  rw [Probability.Poisson.countLaw_singleton]
  norm_num [Nat.factorial]
  linarith [Real.exp_pos (-1)]

end LeanQueueingTheory.Markov.BatchMarkov
