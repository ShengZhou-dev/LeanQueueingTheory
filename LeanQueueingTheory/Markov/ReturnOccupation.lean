import LeanQueueingTheory.Markov.MeanReturn
import Mathlib.Probability.ConditionalProbability

/-! # Regeneration at a state of finite mean return time -/
namespace LeanQueueingTheory.Markov.RandomMapChain
open ProbabilityTheory MeasureTheory Set
open LeanQueueingTheory.Probability.IidSequence
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

private def excursion (o : E) (A : Set E) (x : E) (n : ℕ) : Set (Maps E) :=
  {w | state n x w ∈ A ∧ ∀ k : Fin n,state (k.val+1) x w≠o}

private theorem excursion_meas (o : E) (A : Set E) (x : E) (n : ℕ) : MeasurableSet (excursion o A x n) := by
  apply MeasurableSet.inter ((measurable_state n x) (.of_discrete : MeasurableSet A))
  change MeasurableSet {w : Maps E | ∀ k : Fin n,state (k.val+1) x w≠o}
  rw [ofPred_forall]; exact MeasurableSet.iInter (fun k : Fin n => (measurable_state (k.val+1) x) (measurableSet_singleton o).compl)

variable (K : Kernel E E) [IsMarkovKernel K]
noncomputable def killed (o : E) := K.restrict (measurableSet_singleton o).compl

private theorem excursion_prob (o : E) (A : Set E) (n : ℕ) (x : E) :
    law K (excursion o A x n)=(killed K o^n) x A := by
  classical
  induction n generalizing x with
  | zero =>
    change law K {w : Maps E | x ∈ A ∧ ∀ k : Fin 0,state (k.val+1) x w≠o}=Measure.dirac x A
    by_cases h : x∈A <;> simp [h]
  | succ n ih =>
    let F := {z : E × Maps E | z.1≠o ∧ z.2∈excursion o A z.1 n}
    have hm : MeasurableSet F := (measurable_fst (measurableSet_singleton o).compl).inter
      (measurableSet_setOfPred.mpr (measurable_from_prod_countable_right (fun j => measurableSet_setOfPred.mp (excursion_meas o A j n))))
    have eq : excursion o A x (n+1)=(fun w => (state 1 x w,suffix 1 w)) ⁻¹' F := by
      ext w
      change (_ ∧ ∀ k : Fin (n+1),_) ↔ (_ ∧ _ ∧ ∀ k : Fin n,_)
      rw [show state (n+1) x w=state n (state 1 x w) (suffix 1 w) by rw [←state_add,Nat.add_comm]]
      constructor
      · rintro ⟨last,vis⟩; refine ⟨vis 0,last,fun k => ?_⟩
        rw [←state_add]; simpa only [Fin.val_succ,Nat.add_comm 1] using vis k.succ
      · rintro ⟨first,last,vis⟩; refine ⟨last,fun k => ?_⟩
        cases k using Fin.cases with
        | zero => exact first
        | succ k => simpa only [←state_add,Nat.add_comm 1,Fin.val_succ] using vis k
    rw [eq,show law K ((fun w => (state 1 x w,suffix 1 w)) ⁻¹' F)=_ from (state_tail K 1 x).measure_eq hm,
      pow_one]
    change ((K x).prod (law K)) F=_
    rw [Measure.prod_apply hm,pow_succ]
    change _=((((killed K o)^n) ∘ₖ killed K o) x) A
    rw [Kernel.comp_apply' _ _ _ (.of_discrete : MeasurableSet A),killed,Kernel.restrict_apply,
      ←lintegral_indicator (measurableSet_singleton o).compl]
    apply lintegral_congr; intro j
    by_cases h : j=o
    · simp [h,F]
    · have pre : Prod.mk j ⁻¹' F=excursion o A j n := by ext; simp [F,h]
      rw [pre,indicator_of_mem (by simpa using h)]; exact ih j

noncomputable def occupation (o : E) := Measure.sum (fun n : ℕ => (killed K o^n) o)

theorem occupation_total (o : E) : occupation K o univ=∫⁻ w,returnTime o w ∂law K := by
  rw [occupation,Measure.sum_apply _ .univ]; unfold returnTime
  rw [lintegral_tsum (fun n => (measurable_const.indicator (measurable_avoid o n)).aemeasurable)]
  simp only [lintegral_indicator (measurable_avoid o _),setLIntegral_const,one_mul]
  apply tsum_congr; intro n; rw [←excursion_prob]; congr 1; ext; simp [excursion,avoid]

/-- Normalize expected visits strictly before the next return. All noninitial atoms
balance by shifting the killed powers; preservation of total mass balances the initial atom. -/
theorem normalized_occupation (o : E) (finite : (∫⁻ w,returnTime o w ∂law K)<⊤) :
    let π:=((occupation K o) univ)⁻¹ • occupation K o
    IsProbabilityMeasure π ∧ K.Invariant π := by
  classical
  let η := occupation K o
  have pos : 0<η univ := by
    apply lt_of_lt_of_le _ (le_trans (ENNReal.le_tsum 0 (f := fun n : ℕ => (killed K o^n) o univ))
      (show (∑' n : ℕ,(killed K o^n) o univ)≤η univ from (Measure.sum_apply _ .univ).ge))
    change 0<Measure.dirac o univ; simp
  let : IsFiniteMeasure η := ⟨(occupation_total K o).symm ▸ finite⟩
  have off (A : Set E) (away : o∉A) : (K ∘ₘ η) A=η A := by
    have hA : MeasurableSet A := .of_discrete
    have same (i : E) : K i A=killed K o i A := by
      rw [killed,Kernel.restrict_apply' _ _ _ hA,inter_eq_left.mpr (show A⊆{o}ᶜ from fun x hx e => away ((mem_singleton_iff.mp e) ▸ hx))]
    rw [Measure.bind_apply hA K.aemeasurable,show η=Measure.sum (fun n : ℕ => (killed K o^n) o) from rfl,lintegral_sum_measure,Measure.sum_apply _ hA]
    simp_rw [same]
    have nx (n : ℕ) : (∫⁻ i,killed K o i A ∂(killed K o^n) o)=(killed K o^(n+1)) o A := by
      rw [pow_succ']; exact (Kernel.comp_apply' _ _ _ hA).symm
    simp_rw [nx]
    have h := tsum_eq_zero_add' (f := fun n : ℕ => (killed K o^n) o A) ENNReal.summable
    change _=Measure.dirac o A+_ at h
    simpa only [Measure.dirac_apply' _ hA,indicator_of_notMem away,zero_add] using h.symm
  have inv : K.Invariant η := by
    apply Measure.ext_of_singleton; intro i; by_cases h : i=o
    · subst i
      have mass : (K ∘ₘ η) univ=η univ := by rw [Measure.bind_apply .univ K.aemeasurable]; simp
      have ex := off ({o}ᶜ) (by simp)
      rw [←compl_compl ({o}:Set E),measure_compl (measurableSet_singleton _).compl (measure_ne_top _ _),
        measure_compl (measurableSet_singleton _).compl (measure_ne_top _ _),mass,ex]
    · exact off _ (by simpa using Ne.symm h)
  let π := (η univ)⁻¹ • η
  refine ⟨⟨by change (η univ)⁻¹*η univ=1; exact ENNReal.inv_mul_cancel pos.ne' (measure_ne_top η univ)⟩,?_⟩
  change K ∘ₘ ((η univ)⁻¹ • η)=(η univ)⁻¹ • η; rw [Measure.comp_smul,show K ∘ₘ η=η from inv]

theorem invariant_of_finite_return (o : E) (finite : (∫⁻ w,returnTime o w ∂law K)<⊤) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ K.Invariant π :=
  ⟨_,normalized_occupation K o finite⟩

/-- Distribution of the current state before the first positive return. -/
theorem before_return (o : E) (n : ℕ) :
    ((law K).restrict (avoid o n)).map (state n o)=(killed K o^n) o := by
  ext A hA
  rw [Measure.map_apply (measurable_state n o) hA,Measure.restrict_apply ((measurable_state n o) hA)]
  exact excursion_prob K o A n o

/-- Total expected rewards on one excursion include its initial state
and exclude the returning endpoint. Infinite rewards are allowed. -/
theorem excursion_reward (o : E) (f : E → ℝ≥0∞) :
    (∫⁻ w,∑' n : ℕ,(avoid o n).indicator (fun w => f (state n o w)) w ∂law K)=∫⁻ i,f i ∂occupation K o := by
  have hm : Measurable f:=.of_discrete
  change (∫⁻ w : Maps E,∑' n : ℕ,(avoid o n).indicator (f ∘ state n o) w ∂law K)=_
  rw [lintegral_tsum (fun n => ((hm.comp (measurable_state n o)).indicator (measurable_avoid o n)).aemeasurable),
    occupation,lintegral_sum_measure]
  apply tsum_congr; intro n
  rw [lintegral_indicator (measurable_avoid o n),←before_return K o n,lintegral_map hm (measurable_state n o)]
  rfl

end LeanQueueingTheory.Markov.RandomMapChain
