import Mathlib.Probability.ProbabilityMassFunction.Constructions
import LeanQueueingTheory.Markov.MarkedChain
import LeanQueueingTheory.Queue.MM1Process
import LeanQueueingTheory.Probability.MixedPoisson

/-! # All service completions at an M/M/1 node with feedback

External arrivals have rate one. A busy server completes at rate four;
half of the customers immediately return to the same node. Its population
has stationary load one half. The visible service completions include returns.
-/
namespace LeanQueueingTheory.Network.FeedbackCompletions
open MeasureTheory ProbabilityTheory Set Markov ContinuousTime Probability
open scoped ENNReal NNReal

noncomputable def populationRates : MM1.Rates := ⟨1,2,by norm_num,by norm_num,by norm_num⟩
noncomputable abbrev π := MM1.distribution populationRates
noncomputable def mark : PMF (Fin 5) := PMF.ofFintype (fun _ => (5:ℝ≥0∞)⁻¹) (by norm_num; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
noncomputable abbrev marks := Measure.infinitePi (fun _ : ℕ => mark.toMeasure)
noncomputable abbrev initialLaw := π.prod marks

private theorem mark_prob (m : Fin 5) : mark.toMeasure.real {m}=1/5 := by
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; norm_num [mark]

def next (k : ℕ) (m : Fin 5) := if m=0 then k+1 else if m.val≤2 then k-1 else k

def step (s : ℕ × ℕ) (m : Fin 5) :=
  (next s.1 m,if s.1>0 ∧ m≠0 then s.2+1 else s.2)

theorem same_population (n : ℕ) (s : ℕ × ℕ) (w : ℕ → Fin 5) :
    (MarkedChain.after step n s w).1=MarkedChain.after next n s.1 w := by
  induction n generalizing s w with
  | zero => rfl
  | succ n ih => exact ih (step s (w 0)) (IidSequence.suffix 1 w)

noncomputable def kernel : Kernel ℕ ℕ where
  toFun k := (mark.map (next k)).toMeasure
  measurable' := Measurable.of_discrete
instance : IsMarkovKernel kernel where
  isProbabilityMeasure k := inferInstanceAs (IsProbabilityMeasure (mark.map (next k)).toMeasure)

theorem population_row (k : ℕ) : HasLaw (next k) (kernel k) mark.toMeasure :=
  ⟨Measurable.of_discrete.aemeasurable,PMF.toMeasure_map _ _ Measurable.of_discrete⟩

private theorem cell (k j : ℕ) : (kernel k).real {j}=
    ((if k+1=j then 1 else 0)+(if k-1=j then 2 else 0)+(if k=j then 2 else 0))/5 := by
  change ((mark.map (next k)).toMeasure {(j:ℕ)}).toReal=_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.map_apply,tsum_fintype]
  rw [ENNReal.toReal_sum (fun m _ => by split <;> simp [PMF.apply_ne_top])]
  simp [Fin.sum_univ_succ,mark,next,@eq_comm _ j]; split_ifs <;> norm_num

theorem stationary : kernel.Invariant π := by
  apply Reversibility.invariant_of_singleton
  intro k j
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  simp only [ENNReal.toReal_mul]
  change π.real {k}*(kernel k).real {j}=π.real {j}*(kernel j).real {k}
  rw [cell,cell,MM1.distribution_real_singleton,MM1.distribution_real_singleton]
  have adj (n : ℕ) : MM1.mass populationRates n=2*MM1.mass populationRates (n+1) := by
    have hh := MM1.detailedBalance populationRates n
    change _*1=_*2 at hh; linarith
  by_cases e : k=j
  · subst j; rfl
  by_cases e₁ : k+1=j
  · subst j; simp [show k-1≠k+1 by omega,show k+1+1≠k by omega,adj k]; ring
  by_cases e₂ : j+1=k
  · subst k; simp [show j-1≠j+1 by omega,show j+1+1≠j by omega,adj j]; ring
  simp [e,Ne.symm e,e₁,e₂,show k-1≠j by omega,show j-1≠k by omega]

def count (n k : ℕ) (w : ℕ → Fin 5) := (MarkedChain.after step n (k,0) w).2
noncomputable def emptyWindow (n k : ℕ) := marks.real (count n k ⁻¹' {0})

private theorem stays_positive (n : ℕ) (s : ℕ × ℕ) (hs : 0<s.2) (w) :
    0<(MarkedChain.after step n s w).2 := by
  induction n generalizing s w with
  | zero => exact hs
  | succ n ih =>
    apply ih; change 0<(if s.1>0 ∧ w 0≠0 then s.2+1 else s.2)
    split <;> omega

private theorem hit (n k : ℕ) : marks.real (MarkedChain.after step n (k,1) ⁻¹' (Prod.snd ⁻¹' {0}))=0 := by
  have eq : MarkedChain.after step n (k,1) ⁻¹' (Prod.snd ⁻¹' {0})=∅ := by
    ext w; change (MarkedChain.after step n (k,1) w).2=0 ↔ False
    exact iff_false_intro (stays_positive n (k,1) (Nat.zero_lt_succ 0) w).ne'
  simp [eq]

private theorem recursion (n k : ℕ) :
    emptyWindow (n+1) (k+1)=emptyWindow n (k+2)/5 ∧
    emptyWindow (n+1) 0=(emptyWindow n 1+4*emptyWindow n 0)/5 := by
  let B : Set (ℕ × ℕ) := Prod.snd ⁻¹' {0}
  have recur (j : ℕ) := MarkedChain.backward mark.toMeasure step (j,0) n (B := B) MeasurableSet.of_discrete
  change ∀ j,emptyWindow (n+1) j=∑ m,mark.toMeasure.real {m}*marks.real (MarkedChain.after step n (step (j,0) m) ⁻¹' B) at recur
  have zero (j) : marks.real (MarkedChain.after step n (j,0) ⁻¹' B)=emptyWindow n j := rfl
  have one (j) : marks.real (MarkedChain.after step n (j,1) ⁻¹' B)=0 := hit n j
  constructor
  · rw [recur]; simp [Fin.sum_univ_succ,mark_prob,step,next,zero,one]; ring
  · rw [recur]; simp [Fin.sum_univ_succ,mark_prob,step,next,zero]; ring

theorem void_steps (n : ℕ) : (∀ k,emptyWindow n (k+1)=(1/5:ℝ)^n) ∧
    emptyWindow n 0=(4*(4/5:ℝ)^n-(1/5:ℝ)^n)/3 := by
  induction n with
  | zero =>
    have h (k : ℕ) : emptyWindow 0 k=1 := by
      change marks.real ((fun _ : ℕ → Fin 5 => (0:ℕ)) ⁻¹' {0})=1; simp
    simp [h]; norm_num
  | succ n ih =>
    constructor
    · intro k; rw [(recursion n k).1,ih.1 (k+1),pow_succ]; ring
    · rw [(recursion n 0).2,ih.1 0,ih.2]; simp only [pow_succ]; ring

end LeanQueueingTheory.Network.FeedbackCompletions
