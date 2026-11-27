import LeanQueueingTheory.Markov.RandomPeriod

/-! # Observation at a fresh, independent random duration -/
namespace LeanQueueingTheory.Markov.ConservativeGenerator
open Matrix MeasureTheory ProbabilityTheory Set ContinuousTime NormedSpace
open scoped NNReal Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable (C : ConservativeGenerator I)

theorem independent_observation (μ : Measure ℝ) [IsProbabilityMeasure μ] (support : ∀ᵐ t ∂μ, 0≤t)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → Epochs) (he : ∀ n, Measurable (fun w => (e w).time n))
    (hN : IsPoissonProcess (fun t w => (e w).count t) C.rate P) (i j : I) :
    (μ.prod (P.prod (RandomMapChain.law C.kernel))).real
      {z | RandomMapChain.state ((e z.2.1).count z.1) i z.2.2 = j} = ∫ t, exp (t • C.G) i j ∂μ := by
  let Q := P.prod (RandomMapChain.law C.kernel)
  let X := fun z : ℝ × (Ω × RandomMapChain.Maps I) => RandomMapChain.state ((e z.2.1).count z.1) i z.2.2
  have hm : Measurable X := by
    have y : Measurable (fun z : ℕ × RandomMapChain.Maps I => RandomMapChain.state z.1 i z.2) :=
      measurable_from_prod_countable_right (fun n => RandomMapChain.measurable_state n i)
    exact y.comp ((Epochs.measurable_count (fun n => (he n).comp (measurable_fst.comp measurable_snd))
      measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  let A := X ⁻¹' {j}
  have mA : MeasurableSet A := hm (measurableSet_singleton j)
  let f := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable f (μ.prod Q) := (integrable_const _).indicator mA
  change (μ.prod Q).real A = _
  rw [←integral_indicator_one mA]
  change (∫ z, f z ∂μ.prod Q) = _
  rw [integral_prod f hi]
  apply integral_congr_ae
  filter_upwards [support] with t ht
  let u : ℝ≥0 := ⟨t,ht⟩
  let N := fun (s : ℝ≥0) ω => (e ω).count s
  have h := Uniformization.path_law C.kernel hN i u
  have slice : (fun w => f (t,w)) = (Uniformization.path N i u ⁻¹' {j}).indicator (fun _ => (1:ℝ)) := rfl
  rw [slice]
  have ms : MeasurableSet (Uniformization.path N i u ⁻¹' {j}) := (hm.comp (measurable_prodMk_left (x := t))) (measurableSet_singleton j)
  apply (integral_indicator_one ms).trans
  exact (h.measureReal_eq (p := fun a => a ∈ ({j}:Set I)) (measurableSet_singleton j)).trans (C.transition_eq u i j)

end LeanQueueingTheory.Markov.ConservativeGenerator
