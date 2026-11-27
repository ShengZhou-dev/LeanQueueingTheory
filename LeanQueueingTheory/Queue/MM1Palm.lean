import LeanQueueingTheory.Queue.MM1Delay
import LeanQueueingTheory.Queue.MM1Process
import LeanQueueingTheory.Queue.FCFSCompletion
import LeanQueueingTheory.Probability.ZeroInflatedExponential
import LeanQueueingTheory.Markov.StationaryProposals
import LeanQueueingTheory.ContinuousTime.PoissonMarks

/-! # Waiting and departure times of a stationary FCFS M/M/1 arrival -/
namespace LeanQueueingTheory.MM1
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability LeanQueueingTheory.Markov LeanQueueingTheory.ContinuousTime
open LeanQueueingTheory.Queue
open scoped NNReal ENNReal

variable (r : Rates) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (N : CountPath Ω)

noncomputable abbrev birthSampling (n : ℕ) :=
  ProbabilityTheory.cond ((distribution r).prod (BernoulliBlocks.law r.birthChance))
    {z : ℕ × (ℕ → Bool) | z.2 n = true}

def birthEnvironment (n : ℕ) (z : (ℕ × (ℕ → Bool)) × Ω) :=
  (MarkedChain.after step n z.1.1 z.1.2,(z.2,IidSequence.suffix (n+1) z.1.2))

theorem birth_environment (ha : 0 < r.arrival) (n : ℕ) :
    MeasurePreserving (birthEnvironment (Ω := Ω) n) ((birthSampling r n).prod P)
      ((distribution r).prod (P.prod (BernoulliBlocks.law r.birthChance))) := by
  have hb : marks r {true} ≠ 0 := by
    change bernoulliMeasure true false r.birthChance {true} ≠ 0
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ .of_discrete (by simp) (by decide)]
    apply ENNReal.coe_ne_zero.mpr
    apply ne_of_gt
    change 0 < (⟨r.arrival/(r.speed:ℝ),_⟩ : ℝ≥0)
    exact (show 0 < r.arrival/(r.speed:ℝ) from div_pos ha r.speed_pos)
  exact MarkedChain.conditioned_environment step (fun _ => Measurable.of_discrete) (marks r) (embedded r)
    (step_law r) P (distribution r) (embedded_reversible r).invariant n (measurableSet_singleton true) hb

noncomputable def taggedTime (k : ℕ) (z : ℕ × (Ω × (ℕ → Bool))) :=
  FCFS.completion k z.1 (fun u => MarkedPoisson.rejected N u z.2)

noncomputable def delayProb (k : ℕ) : unitInterval :=
  ⟨r.rho^k,pow_nonneg r.rho_nonneg _,pow_le_one₀ r.rho_nonneg r.rho_lt_one.le⟩

/-- With k=1 this is the wait, with k=0 the sojourn. Both times
are read from exactly the same future potential completions. -/
theorem tagged_time_law (hN : IsPoissonProcess N r.speed P) (k : ℕ) :
    HasLaw (taggedTime N k) (ZeroInflatedExponential.law (delayProb r k) (r.service-r.arrival))
      ((distribution r).prod (P.prod (BernoulliBlocks.law r.birthChance))) := by
  let μ : ℝ≥0 := ⟨r.service,r.service_pos.le⟩
  have hμ : Poisson.discardedRate r.speed r.birthChance = μ := Subtype.ext r.scaled_death
  have hS := (MarkedPoisson.processes N r.birthChance hN).2
  rw [hμ] at hS
  apply ZeroInflatedExponential.of_tail
  · exact (FCFS.measurable_completion k).comp (measurable_fst.prodMk
      ((measurable_pi_iff.mpr hS.measurable).comp measurable_snd))
  · exact fun _ => FCFS.nonneg ..
  · exact sub_pos.mpr r.stable
  · intro t
    have h := FCFS.completion_tail hS (show 0 < μ from r.service_pos) (distribution r) k t
    apply h.trans
    simpa only [μ,Poisson.countLaw,clock,delayProb,Nat.add_comm k,neg_mul] using clock_tail r t k

theorem observed_time_law (hN : IsPoissonProcess N r.speed P) (ha : 0 < r.arrival) (k n : ℕ) :
    HasLaw (taggedTime N k ∘ birthEnvironment n)
      (ZeroInflatedExponential.law (delayProb r k) (r.service-r.arrival)) ((birthSampling r n).prod P) :=
  (tagged_time_law r N hN k).comp (birth_environment (P := P) r ha n).hasLaw

/-- The printed expression in (4.1.29) starts at one, whereas a
positive-load FCFS arrival has a strictly positive probability of waiting. -/
theorem printed_4_1_29_at_zero (ha : 0 < r.arrival) :
    cdf (ZeroInflatedExponential.law (delayProb r 1) (r.service-r.arrival)) 0 ≠
      1-r.rho+r.rho*Real.exp (-(r.service-r.arrival)*0) := by
  rw [ZeroInflatedExponential.cdf_nonneg _ (sub_pos.mpr r.stable) le_rfl]
  have hρ : 0 < r.rho := div_pos ha r.service_pos
  simp only [delayProb,pow_one,mul_zero,neg_zero,Real.exp_zero,mul_one]
  linarith

end LeanQueueingTheory.MM1
