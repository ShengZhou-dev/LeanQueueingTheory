import LeanQueueingTheory.Probability.IidBlocks
import LeanQueueingTheory.Probability.IidSequence
import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! # Independent Bernoulli marks in successive finite blocks

The count is formed on the actual mark sequence. Its law agrees with
Mathlib's cardinality-of-a-random-subset construction of the binomial law.
-/
namespace LeanQueueingTheory.Probability.BernoulliBlocks
open MeasureTheory ProbabilityTheory Set
open IidSequence
open scoped ENNReal
noncomputable abbrev law (p : unitInterval) := Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p)

def tally (n : ℕ) (w : ℕ → Bool) : ℕ := ∑ j ∈ Finset.range n, if w j then 1 else 0

@[fun_prop] theorem measurable_tally (n : ℕ) : Measurable (tally n) :=
  Finset.measurable_fun_sum _ (fun j _ => (Measurable.of_discrete (f := fun b : Bool => if b then (1:ℕ) else 0)).comp (measurable_pi_apply j))

theorem tally_add (n m : ℕ) (w : ℕ → Bool) : tally (n+m) w = tally n w + tally m (suffix n w) := by
  simp only [tally,Finset.sum_range_add,suffix]
  rfl

theorem tally_mono (w : ℕ → Bool) : Monotone (fun n => tally n w) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tally_add]
  omega

theorem tally_le (n : ℕ) (w : ℕ → Bool) : tally n w ≤ n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally,Finset.sum_range_succ] at ih ⊢
    split <;> omega

theorem tally_law (p : unitInterval) (n : ℕ) : HasLaw (tally n) (binomial n p) (law p) := by
  let keep := fun (j : ℕ) (b : Bool) => j < n ∧ b = true
  let F := fun w : ℕ → Bool => fun j => keep j (w j)
  have hkeep (j) : Measurable (keep j) := .of_discrete
  have hmap (j : ℕ) : (bernoulliMeasure true false p).map (keep j) =
      bernoulliMeasure (j ∈ Iio n) False p := by
    rw [map_bernoulliMeasure]
    simp [keep]
  have hm : Measurable F := measurable_pi_iff.mpr (fun j => (hkeep j).comp (measurable_pi_apply j))
  have hp : (law p).map F = Measure.infinitePi (fun j : ℕ => bernoulliMeasure (j ∈ Iio n) False p) := by
    change (Measure.infinitePi _).map (fun w j => keep j (w j)) = _
    rw [Measure.infinitePi_map_pi _ hkeep]
    simp only [hmap]
  let S := fun w : ℕ → Bool => {j | keep j (w j)}
  have hS : Measurable S := MeasurableEquiv.setOfPred.measurable.comp hm
  have hs : (law p).map S = setBernoulli (Iio n) p := by
    rw [setBernoulli_eq_map]
    change (law p).map ((fun f : ℕ → Prop => {j | f j}) ∘ F) = _
    rw [← Measure.map_map (show Measurable (fun f : ℕ → Prop => {j | f j}) from MeasurableEquiv.setOfPred.measurable) hm,hp]
    rfl
  have eq (w : ℕ → Bool) : (S w).ncard = tally n w := by
    have he : S w = (Finset.filter (fun j => w j = true) (Finset.range n) : Finset ℕ) := by ext j; simp [S,keep]
    rw [he,Set.ncard_coe_finset,Finset.card_eq_sum_ones,Finset.sum_filter]
    rfl
  refine ⟨(measurable_tally n).aemeasurable,?_⟩
  rw [binomial,← hs,Measure.map_map (by fun_prop) hS]
  exact congrArg (fun f => (law p).map f) (funext (fun w => (eq w).symm))

theorem tally_tail_law (p : unitInterval) (n : ℕ) : HasLaw (fun w => (tally n w,suffix n w))
    ((binomial n p).prod (law p)) (law p) := by
  let f := fun v : Fin n → Bool => ∑ j, if v j then 1 else 0
  have hf : Measurable f := .of_discrete
  have eq : f ∘ (fun w : ℕ → Bool => fun j : Fin n => w j) = tally n := by
    funext w
    exact Fin.sum_univ_eq_sum_range (fun j => if w j then 1 else 0) n
  have h := (prefix_indep_suffix (bernoulliMeasure true false p) n).comp hf measurable_id
  rw [eq] at h
  exact h.hasLaw_prod (tally_law p n) (suffix_law _ n)

/-- Success totals in consecutive blocks have product binomial law, including
empty blocks and an arbitrary starting position. -/
theorem block_masses (p : unitInterval) {n : ℕ} (t : Fin (n+1) → ℕ) (ht : Monotone t) (a : Fin n → ℕ) :
    law p {w | ∀ j, tally (t j.succ - t j.castSucc) (suffix (t j.castSucc) w) = a j} =
      ∏ j, binomial (t j.succ-t j.castSucc) p {a j} :=
  IidBlocks.block_masses tally _ _ measurable_tally (tally_tail_law p) t ht a

end LeanQueueingTheory.Probability.BernoulliBlocks
