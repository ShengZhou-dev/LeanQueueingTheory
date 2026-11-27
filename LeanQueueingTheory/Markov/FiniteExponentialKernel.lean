import LeanQueueingTheory.Markov.PhaseDecay
import LeanQueueingTheory.Markov.FiniteJumpRates

/-! # The matrix exponential of a conservative finite generator as a path law -/
namespace LeanQueueingTheory.Markov
open Matrix NormedSpace MeasureTheory ProbabilityTheory Set PhaseType
open scoped NNReal ENNReal Matrix.Norms.Operator

structure ConservativeGenerator (I : Type*) [Fintype I] where
  G : Matrix I I ℝ
  off : ∀ i j, i≠j → 0 ≤ G i j
  balanced : ∀ i, ∑ j, G i j = 0

namespace ConservativeGenerator
variable {I : Type*} [Fintype I] [DecidableEq I] (C : ConservativeGenerator I)
set_option backward.isDefEq.respectTransparency false

noncomputable def rate : ℝ≥0 := ⟨clock C.G,(clock_pos C.G).le⟩

theorem killed_sum (i : I) : ∑ j, killed C.G i j = 1 := by
  simp [killed,Matrix.one_apply,Finset.sum_add_distrib,← Finset.mul_sum,C.balanced]

noncomputable def proposal (i : I) : PMF I := PMF.ofFintype
  (fun j => ENNReal.ofReal (killed C.G i j)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => killed_nonneg C.G C.off i j),C.killed_sum,ENNReal.ofReal_one])

variable [MeasurableSpace I] [MeasurableSingletonClass I]
noncomputable def kernel : Kernel I I := ⟨fun i => (C.proposal i).toMeasure,.of_discrete⟩
instance : IsMarkovKernel C.kernel := ⟨fun i => inferInstanceAs (IsProbabilityMeasure (C.proposal i).toMeasure)⟩

theorem proposal_matrix (i j : I) : (C.kernel i).real {j} = killed C.G i j := by
  rw [measureReal_def]
  change ((C.proposal i).toMeasure {j}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (killed_nonneg _ C.off i j)

theorem steps (n : ℕ) (i j : I) : ((C.kernel^n) i).real {j} = ((killed C.G)^n) i j := by
  induction n generalizing i j with
  | zero =>
    change (Measure.dirac i).real {j} = (1 : Matrix I I ℝ) i j
    by_cases e : i=j <;> simp [measureReal_def,Matrix.one_apply,e]
  | succ n ih =>
    rw [pow_succ',pow_succ]
    change (C.kernel ∘ₘ (C.kernel^n) i).real {j} = _
    let := Uniformization.pow_markov C.kernel n
    rw [FiniteInvariant.comp_singleton,Matrix.mul_apply]
    simp only [ih,C.proposal_matrix]

theorem transition_eq (t : ℝ≥0) (i j : I) :
    (Uniformization.transition C.kernel C.rate t i).real {j} = exp ((t:ℝ) • C.G) i j := by
  let ν := Probability.Poisson.countLaw C.rate t
  let f := fun n : ℕ => ν {n} * (C.kernel^n) i {j}
  have mix : (Uniformization.transition C.kernel C.rate t i) {j} = ∑' n, f n := by
    change (Measure.sum (fun n => ν {n} • (C.kernel^n) i)) {j} = _
    rw [Measure.sum_apply _ (measurableSet_singleton j)]
    rfl
  let : IsProbabilityMeasure (Uniformization.mix C.kernel ν i) := inferInstance
  have fin : ∑' n, f n ≠ ⊤ := by rw [←mix]; exact measure_ne_top (Uniformization.mix C.kernel ν i) _
  have e := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) (((t:ℝ)*clock C.G) • killed C.G)) i) j
  have result := e.mul_left (Real.exp (-((t:ℝ)*clock C.G)))
  rw [measureReal_def,mix,ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top fin),poisson_expansion,Matrix.smul_apply,smul_eq_mul,←result.tsum_eq]
  apply tsum_congr
  intro n
  rw [show (f n).toReal = ν.real {n} * ((C.kernel^n) i).real {j} from ENNReal.toReal_mul,
    C.steps,show ν.real {n} = _ from Probability.Poisson.countLaw_singleton C.rate t n]
  simp only [rate,smul_pow,Matrix.smul_apply,smul_eq_mul]
  change Real.exp (-(clock C.G*(t:ℝ))) * (clock C.G*(t:ℝ))^n/n.factorial * _ = _
  rw [mul_comm (clock C.G) (t:ℝ)]
  ring

end ConservativeGenerator
end LeanQueueingTheory.Markov
