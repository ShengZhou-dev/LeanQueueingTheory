import LeanQueueingTheory.Markov.MarkedHistory
import Mathlib.Probability.Distributions.Bernoulli

/-! # Factorization of an output flag from its incoming stationary flux -/
namespace LeanQueueingTheory.Markov.MarkedOutput
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

theorem joint_of_flux (Q : Measure Ω) [IsProbabilityMeasure Q] (π : Measure E) [IsProbabilityMeasure π]
    (flag : Ω → Bool) (post : Ω → E) (hf : Measurable flag) (hs : Measurable post) (stat : HasLaw post π Q)
    (p : unitInterval) (flux : ∀ j,Q {w | flag w=true ∧ post w=j}=(unitInterval.toNNReal p:ℝ≥0∞)*π {j}) :
    HasLaw (fun w => (flag w,post w)) ((bernoulliMeasure true false p).prod π) Q := by
  let m := bernoulliMeasure true false p
  let Z := fun w => (flag w,post w)
  have hit (j : E) : Q (Z ⁻¹' {(true,j)})=m {true}*π {j} := by
    have e : Z ⁻¹' {(true,j)}={w | flag w=true ∧ post w=j} := by ext; simp [Z,Prod.mk.injEq]
    rw [e,flux,show m {true}=(unitInterval.toNNReal p:ℝ≥0∞) from bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by decide)]
  have hm : Measurable Z := hf.prodMk hs
  refine ⟨hm.aemeasurable,Measure.ext_of_singleton (fun z => ?_)⟩
  rcases z with ⟨b,j⟩
  rw [Measure.map_apply hm (measurableSet_singleton _),←singleton_prod_singleton,Measure.prod_prod]
  change Q (Z ⁻¹' ({b} ×ˢ {j}))=m {b}*π {j}; rw [singleton_prod_singleton]
  cases b with
  | true => exact hit j
  | false =>
    have union : (Z ⁻¹' {(false,j)}) ∪ (Z ⁻¹' {(true,j)})=post ⁻¹' {j} := by
      ext w; cases e : flag w <;> simp [e,Z]
    have hd := Disjoint.preimage Z (disjoint_singleton.mpr (by simp) : Disjoint ({(false,j)}:Set (Bool × E)) {(true,j)})
    have hu := measure_union (μ := Q) hd (hm (measurableSet_singleton _))
    rw [union,show Q (post ⁻¹' {j})=π {j} from stat.measure_eq (measurableSet_singleton j),hit] at hu
    have sum : m {false}+m {true}=1 := by rw [←measure_union (disjoint_singleton.mpr (by decide)) (measurableSet_singleton _),show ({false}:Set Bool)∪{true}=univ by ext b; cases b <;> simp,measure_univ]
    apply (ENNReal.add_left_inj (a := m {true}*π {j}) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
    rw [←hu,←add_mul,sum,one_mul]

end LeanQueueingTheory.Markov.MarkedOutput
