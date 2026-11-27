import LeanQueueingTheory.Markov.BlockClockLaw

/-! # Summable powers of the rate matrix of a stationary clock -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I] (B : BlockClock J I)
  [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)]

noncomputable abbrev rateMatrix := Green.real (Green.rate B.blocks.up B.blocks.stay B.blocks.down)

theorem stationary_layers (μ : Measure (StripState J I)) [IsProbabilityMeasure μ]
    (steady : ∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ)
    (o : J) (conn : B.events.Communicates) :
    ∀ n, Green.Blocks.layer μ.toPMF n=Green.Blocks.layer μ.toPMF 0*(Green.rate B.blocks.up B.blocks.stay B.blocks.down)^n := by
  let p:=μ.toPMF
  have inv:=(Uniformization.invariant_iff _ B.positive μ).mp steady
  have bal : MarkedEpochs.act p B.blocks.step=p := by
    funext y
    have e:=congrArg (fun m : Measure (StripState J I) => m {y}) inv
    change (B.events.kernel ∘ₘ μ) {y}=μ {y} at e
    rw [Measure.bind_apply (measurableSet_singleton _) B.events.kernel.aemeasurable,lintegral_countable'] at e
    simpa only [p,MarkedEpochs.act,Measure.toPMF_apply,←B.atoms,mul_comm] using e
  apply B.blocks.stationary_layers p bal _ o
  · intro x; simp_rw [←B.atoms]; exact B.events.clock_path (conn x _)
  · intro x; simp_rw [←B.atoms]; exact (B.events.kernel x).toPMF.tsum_coe

theorem series (μ : Measure (StripState J I)) [IsProbabilityMeasure μ]
    (steady : ∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ)
    (o : J) (conn : B.events.Communicates) : HasSum (fun n : ℕ => B.rateMatrix^n) (1-B.rateMatrix)⁻¹ := by
  apply Green.Blocks.real_resolvent (p:=μ.toPMF) _ (B.stationary_layers μ steady o conn)
  exact fun i => B.events.positive_atoms conn μ ((Uniformization.invariant_iff _ B.positive μ).mp steady) (.inr (0,i))

theorem finite_rate (μ : Measure (StripState J I)) [IsProbabilityMeasure μ]
    (steady : ∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ)
    (o : J) (conn : B.events.Communicates) (i j : I) : Green.rate B.blocks.up B.blocks.stay B.blocks.down i j≠⊤ := by
  have pos (i : I) : 0<μ.toPMF (.inr (0,i)) := B.events.positive_atoms conn μ
    ((Uniformization.invariant_iff _ B.positive μ).mp steady) _
  have f:=Green.Blocks.finite_series pos (B.stationary_layers μ steady o conn) i j
  exact ne_top_of_le_ne_top f (by simpa only [pow_one] using
    (ENNReal.le_tsum (f:=fun n : ℕ => ((Green.rate B.blocks.up B.blocks.stay B.blocks.down)^n) i j) 1))

end LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
