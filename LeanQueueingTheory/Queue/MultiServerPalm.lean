import LeanQueueingTheory.Queue.ErlangCDelay
import LeanQueueingTheory.Markov.BirthDeathProposals
import LeanQueueingTheory.ContinuousTime.PoissonMarks
import LeanQueueingTheory.Queue.FCFSCompletion
import LeanQueueingTheory.Probability.ZeroInflatedExponential

/-! # FCFS delay at an arrival to a stationary M/M/s queue

The same uniform proposal that moves the queue also determines the arrival
mark. Given an arrival at any fixed proposal index, the pre-arrival queue
and all later service proposals have an explicitly derived joint law.
-/
namespace LeanQueueingTheory.Queue.MultiServer
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability LeanQueueingTheory.Markov LeanQueueingTheory.ContinuousTime
open scoped ENNReal NNReal

noncomputable def arrivalFlag (b u : unitInterval) : Bool := if u ≤ b then true else false

@[fun_prop] theorem measurable_arrivalFlag (b : unitInterval) : Measurable (arrivalFlag b) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem arrivalFlag_law (b : unitInterval) : HasLaw (arrivalFlag b) (bernoulliMeasure true false b) volume := by
  refine ⟨(measurable_arrivalFlag b).aemeasurable,Measure.ext_of_singleton (fun i => ?_)⟩
  rw [Measure.map_apply (measurable_arrivalFlag b) (measurableSet_singleton _)]
  cases i with
  | false =>
    have he : arrivalFlag b ⁻¹' {false} = Ioi b := by ext u; simp [arrivalFlag]
    rw [he,unitInterval.volume_Ioi,bernoulliMeasure_apply_of_notMem_of_mem b .of_discrete (by decide) (by simp)]
    rw [← unitInterval.coe_symm_eq b,← unitInterval.coe_toNNReal (unitInterval.symm b), ENNReal.ofReal_coe_nnreal]
  | true =>
    have he : arrivalFlag b ⁻¹' {true} = Iic b := by ext u; simp [arrivalFlag]
    rw [he,unitInterval.volume_Iic,bernoulliMeasure_apply_of_mem_of_notMem b .of_discrete (by simp) (by decide)]
    rw [← unitInterval.coe_toNNReal b, ENNReal.ofReal_coe_nnreal]

abbrev Uniforms := ℕ → unitInterval
noncomputable abbrev uniformLaw := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))

theorem flags_preserving (b : unitInterval) :
    MeasurePreserving (fun w : Uniforms => fun j => arrivalFlag b (w j)) uniformLaw (BernoulliBlocks.law b) := by
  refine ⟨measurable_pi_iff.mpr (fun j => (measurable_arrivalFlag b).comp (measurable_pi_apply j)),?_⟩
  rw [uniformLaw,Measure.infinitePi_map_pi _ (fun _ => measurable_arrivalFlag b)]
  simp only [(arrivalFlag_law b).map_eq]

variable (a : ℝ≥0) (s : ℕ) (hs : 0 < s)
noncomputable abbrev arrivalCut := (proposalClock a s hs none).birthCut 0

theorem saturated_step {n : ℕ} (hn : s ≤ n) (u : unitInterval) :
    (proposalClock a s hs none).propose n u = if arrivalFlag (arrivalCut a s hs) u then n+1 else n-1 := by
  let C := proposalClock a s hs none
  have hd : C.activeCut n = 1 := by
    apply Subtype.ext
    change ((a:ℝ) + (if n=0 then (0:ℝ) else ((min n s : ℕ):ℝ)))/(a+s) = 1
    rw [if_neg (by omega), min_eq_right hn]
    exact div_self (show 0 < (a:ℝ) + s by positivity).ne'
  change (if u ≤ C.birthCut 0 then n+1 else if u ≤ C.activeCut n then n-1 else n) = _
  rw [hd,if_pos (show u ≤ 1 from u.2.2)]
  change (if u ≤ C.birthCut 0 then n+1 else n-1) = if (if u ≤ C.birthCut 0 then true else false) then n+1 else n-1
  split <;> rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (N : CountPath Ω)

noncomputable def serviceCount (t : ℝ≥0) (z : Ω × Uniforms) : ℕ :=
  MarkedPoisson.rejected N t (z.1,fun j => arrivalFlag (arrivalCut a s hs) (z.2 j))

theorem service_process (hN : IsPoissonProcess N (a+s) P) :
    IsPoissonProcess (serviceCount a s hs N) s (P.prod uniformLaw) := by
  let b := arrivalCut a s hs
  have hr : Poisson.discardedRate (a+s) b = s := by
    apply Subtype.ext
    change ((a:ℝ)+s)*(1-(a:ℝ)/(a+s)) = s
    field_simp [show (a:ℝ)+s ≠ 0 from (show 0 < (a:ℝ)+s by positivity).ne']
    ring
  rw [← hr]
  exact ((MarkedPoisson.processes N b hN).2).pullback ((MeasurePreserving.id P).prod (flags_preserving b))

variable (hload : (a:ℝ) < s)

noncomputable def delayChance : unitInterval :=
  ⟨erlangC a s,by rw [← busy_probability a s hs hload]; exact measureReal_nonneg,
    by rw [← busy_probability a s hs hload]; exact measureReal_le_one⟩

noncomputable def wait (z : ℕ × (Ω × Uniforms)) : ℝ :=
  FCFS.completion s z.1 (fun t => serviceCount a s hs N t z.2)

theorem wait_law (hN : IsPoissonProcess N (a+s) P) :
    HasLaw (wait a s hs N) (ZeroInflatedExponential.law (delayChance a s hs hload) ((s:ℝ)-a))
      ((steady a s hs hload).prod (P.prod uniformLaw)) := by
  have hS := service_process a s hs N hN
  apply ZeroInflatedExponential.of_tail
  · exact (FCFS.measurable_completion s).comp (measurable_fst.prodMk
      ((measurable_pi_iff.mpr hS.measurable).comp measurable_snd))
  · exact fun _ => FCFS.nonneg ..
  · exact sub_pos.mpr hload
  · intro t
    exact (FCFS.completion_tail hS (by exact_mod_cast hs) (steady a s hs hload) s t).trans
      (fcfs_wait_tail a s hs hload t)

noncomputable def arrivalSampling (n : ℕ) : Measure (ℕ × Uniforms) :=
  ProbabilityTheory.cond ((steady a s hs hload).prod uniformLaw)
    {z : ℕ × Uniforms | z.2 n ≤ arrivalCut a s hs}

noncomputable def afterArrival (n : ℕ) (z : (ℕ × Uniforms) × Ω) : ℕ × (Ω × Uniforms) :=
  (MarkedChain.after (proposalClock a s hs none).propose n z.1.1 z.1.2,
    (z.2,IidSequence.suffix (n+1) z.1.2))

theorem arrival_environment (ha : 0 < a) (n : ℕ) :
    MeasurePreserving (afterArrival (Ω := Ω) a s hs n) ((arrivalSampling a s hs hload n).prod P)
      ((steady a s hs hload).prod (P.prod uniformLaw)) := by
  let C := proposalClock a s hs none
  let R := rates a s hs none
  have hπ : C.kernel.Invariant (steady a s hs hload) := by
    apply (C.reversible _ ?_).invariant
    intro i
    simpa only [BirthDeath.Rates.singleton_mass] using R.mass_balance.detailedBalance i
  have hb : (volume : Measure unitInterval) (Iic (arrivalCut a s hs)) ≠ 0 := by
    rw [unitInterval.volume_Iic, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    change 0 < (a:ℝ)/((a:ℝ)+s)
    positivity
  exact MarkedChain.conditioned_environment C.propose C.measurable_propose volume C.kernel C.propose_law P
    _ hπ n measurableSet_Iic hb

/-- The waiting time on the conditioned queue trajectory, including its
probability of zero and its complete positive part. -/
theorem tagged_wait_law (hN : IsPoissonProcess N (a+s) P) (ha : 0 < a) (n : ℕ) :
    HasLaw (wait a s hs N ∘ afterArrival a s hs n)
      (ZeroInflatedExponential.law (delayChance a s hs hload) ((s:ℝ)-a))
      ((arrivalSampling a s hs hload n).prod P) :=
  (wait_law a s hs N hload hN).comp (arrival_environment (P := P) a s hs hload ha n).hasLaw

theorem mean_tagged_wait (hN : IsPoissonProcess N (a+s) P) (ha : 0 < a) (n : ℕ) :
    ∫ z, wait a s hs N (afterArrival a s hs n z) ∂((arrivalSampling a s hs hload n).prod P) =
      erlangC a s / ((s:ℝ)-a) := (tagged_wait_law a s hs N hload hN ha n).integral_eq.trans
    (ZeroInflatedExponential.mean _ (sub_pos.mpr hload))

theorem variance_tagged_wait (hN : IsPoissonProcess N (a+s) P) (ha : 0 < a) (n : ℕ) :
    variance (wait a s hs N ∘ afterArrival a s hs n) ((arrivalSampling a s hs hload n).prod P) =
      erlangC a s * (2-erlangC a s) / ((s:ℝ)-a)^2 := by
  have h := tagged_wait_law a s hs N hload hN ha n
  change _ = ((delayChance a s hs hload):ℝ)*(2-(delayChance a s hs hload:ℝ))/((s:ℝ)-a)^2
  rw [← ZeroInflatedExponential.variance_eq (delayChance a s hs hload) (sub_pos.mpr hload), ← h.map_eq,
    variance_map measurable_id.aemeasurable h.aemeasurable]
  rfl

end LeanQueueingTheory.Queue.MultiServer
