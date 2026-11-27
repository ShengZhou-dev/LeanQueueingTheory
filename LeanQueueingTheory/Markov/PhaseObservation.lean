import LeanQueueingTheory.Markov.PhaseTensorKernel
import LeanQueueingTheory.Markov.FiniteExponentialKernel

/-! # Observing a finite Markov process at an independent PH lifetime -/
namespace LeanQueueingTheory.Markov.PhaseObservation
open Matrix NormedSpace MeasureTheory ProbabilityTheory Set PhaseType
open scoped NNReal ENNReal Matrix.Norms.Operator Kronecker
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (C : ConservativeGenerator I) (S : Representation J)

noncomputable def combined := sumGenerator C.G S.generator
noncomputable def visits := (-(combined C S))⁻¹
noncomputable def initial (i : I) (p : I×J) : ℝ := if i=p.1 then S.initial p.2 else 0
noncomputable def occupation (i : I) := initial S i ᵥ* visits C S
noncomputable def terminal (i j : I) := ∑ l, occupation C S i (j,l) * S.exitRate l

theorem transient : IsUnit (combined C S) := sumGenerator_unit _ C.off (fun i => (C.balanced i).le) S
theorem balance (i : I) : occupation C S i ᵥ* (-(combined C S)) = initial S i := by
  rw [occupation,vecMul_vecMul,visits,nonsing_inv_mul _ ((-(combined C S)).isUnit_iff_isUnit_det.mp (transient C S).neg),vecMul_one]

noncomputable def joint (p : I×J) : Representation (I×J) :=
  fromPhase (combined C S) (sumGenerator_off C.off S.off_diag) (fun ⟨i,j⟩ => by
    rw [combined,sumGenerator_row,C.balanced,zero_add]; exact S.row_sum _) (transient C S) p

/-- Uniformized transient visits are summable without imposing an extra
hypothesis on the queue or the phase representation. -/
theorem summable_visits : Summable (fun m : ℕ => (killed (combined C S))^m) :=
  Substochastic.summable_powers _ (killed_nonneg _ (sumGenerator_off C.off S.off_diag))
    (killed_row _ (fun ⟨i,j⟩ => by rw [combined,sumGenerator_row,C.balanced,zero_add]; exact S.row_sum _))
    (killed_unit _ (transient C S))

theorem exponential_exit (i j : I) {t : ℝ} (ht : 0 ≤ t) :
    (∑ l, (initial S i ᵥ* exp (t • combined C S)) (j,l) * S.exitRate l) =
      exp (t • C.G) i j * S.density t := by
  rw [combined,exp_sumGenerator _ _ ht]
  have row (l : J) : (initial S i ᵥ* (exp (t • C.G) ⊗ₖ exp (t • S.generator))) (j,l) =
      exp (t • C.G) i j * (((fun k => (S.initial k:ℝ)) ᵥ* exp (t • S.generator)) l) := by
    change (∑ p : I×J, (if i=p.1 then (S.initial p.2:ℝ) else 0)*
      (exp (t • C.G) p.1 j * exp (t • S.generator) p.2 l)) = _
    rw [Fintype.sum_prod_type]
    simp only [ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp only [vecMul,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [row,mul_assoc,←Finset.mul_sum]
  rw [Representation.density,Representation.pairing_eq,dotProduct_mulVec]
  rfl

theorem sampled_matrix (i j : I) :
    (∫ t, exp (t • C.G) i j ∂S.lifetime) = terminal C S i j := by
  let F : Matrix (I×J) (I×J) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (fun l => (initial S i ᵥ* M) (j,l)) ⬝ᵥ S.exitRate
      map_add' := by intro A B; rw [vecMul_add]; exact add_dotProduct _ _ _
      map_smul' := by intro r A; rw [vecMul_smul]; exact smul_dotProduct _ _ _ }
  classical
  obtain ⟨l⟩ : Nonempty J := by
    by_contra! h
    have z := S.normalized
    simp at z
  let H := joint C S (i,l)
  have eq := F.integral_comp_comm (H.integrable_decay (s := 0) le_rfl 0).1
  change (∫ t in Ioi (0:ℝ), F (weighted (shifted H.generator 0) 0 t)) = F (kernelMoment (shifted H.generator 0) 0) at eq
  rw [H.kernel_moments (s := 0) le_rfl 0] at eq
  simp only [weighted,pow_zero,one_smul,shifted,zero_smul,sub_zero,Nat.factorial_zero,Nat.cast_one,zero_add,pow_one] at eq
  change _ = terminal C S i j at eq
  rw [←eq,Representation.lifetime,integral_withDensity_eq_integral_toReal_smul
    S.density_continuous.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  change (ENNReal.ofReal (S.density t)).toReal * exp (t • C.G) i j =
    ∑ l, (initial S i ᵥ* exp (t • combined C S)) (j,l)*S.exitRate l
  rw [exponential_exit _ _ _ _ ht.le,ENNReal.toReal_ofReal (S.density_nonneg ht.le),mul_comm]

end LeanQueueingTheory.Markov.PhaseObservation
