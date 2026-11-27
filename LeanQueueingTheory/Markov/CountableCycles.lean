import LeanQueueingTheory.Markov.InvariantUniqueness
import LeanQueueingTheory.Markov.ReversibleKernel

/-! # Kolmogorov's cycle test on a countable stationary chain -/
namespace LeanQueueingTheory.Markov.Reversibility
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
variable (K : Kernel E E) [IsMarkovKernel K]

noncomputable abbrev entry (x y : E) := (K x).real {y}

omit [Countable E] [MeasurableSingletonClass E] [IsMarkovKernel K] in
theorem reachable_of_walk {x y : E} (u : Walk E x y) (pos : 0 < u.flow (entry K)) :
    Relation.ReflTransGen (fun x y : E => 0 < K x {y}) x y := by
  induction u with
  | nil => exact .refl
  | @step i j k u ih =>
    change 0 < entry K i j*u.flow (entry K) at pos
    have w := u.flow_nonneg (q := entry K) (fun _ _ => measureReal_nonneg)
    have ij := pos_of_mul_pos_left pos w
    exact (ih (pos_of_mul_pos_right pos measureReal_nonneg)).head (ENNReal.toReal_pos_iff.mp ij).1

/-- If an invariant finite measure is no larger at one state than another
invariant measure, irreducibility extends that order to all states. -/
theorem dominated_of_atom (μ ν : Measure E) [IsFiniteMeasure μ] (hm : K.Invariant μ) (hn : K.Invariant ν)
    (o : E) (ho : μ {o} ≤ ν {o}) (conn : Communicates (entry K)) : μ ≤ ν := by
  let ξ := μ ⊓ ν
  have leμ : ξ ≤ μ := inf_le_left
  let : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ leμ
  have hd := invariant_sub K μ ξ hm (invariant_inf K μ ν hm hn) leμ
  have zero : (μ-ξ) {o} = 0 := by
    rw [Measure.sub_apply (measurableSet_singleton o) leμ,show ξ {o} = _ from common_singleton μ ν o,min_eq_left ho,tsub_self]
  have eq : μ-ξ = 0 := by
    apply Measure.ext_of_singleton
    intro x
    by_contra he
    obtain ⟨u,h⟩ := conn x o
    have hp : 0 < (μ-ξ) {x} := pos_iff_ne_zero.mpr he
    exact (invariant_positive K _ hd hp (reachable_of_walk K u h)).ne' zero
  have h := Measure.sub_add_cancel_of_le leμ
  rw [eq,zero_add] at h
  exact h ▸ (inf_le_right : ξ ≤ ν)

private noncomputable def weighted (w : E → ℝ) : Measure E :=
  Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac i)

omit [Countable E] in
private theorem atom (w : E → ℝ) (i : E) : weighted w {i} = ENNReal.ofReal (w i) :=
  Measure.sum_smul_dirac_singleton

private theorem weighted_invariant {w : E → ℝ} (hw : ∀ i, 0 ≤ w i) (hd : Detailed (entry K) w) :
    K.Invariant (weighted w) := by
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.bind_apply (measurableSet_singleton j) K.aemeasurable,lintegral_countable']
  simp only [atom]
  have bal (i) : K i {j} * ENNReal.ofReal (w i) = ENNReal.ofReal (w j)*K j {i} := by
    rw [mul_comm,←ofReal_measureReal (μ := K i),←ofReal_measureReal (μ := K j),
      ←ENNReal.ofReal_mul (hw _),←ENNReal.ofReal_mul (hw _),hd]
  simp_rw [bal]
  rw [ENNReal.tsum_mul_left]
  have row : (∑' i, K j {i}) = 1 := by
    have h := lintegral_countable' (μ := K j) (f := fun _ => (1:ℝ≥0∞))
    simpa using h.symm
  rw [row,mul_one]

omit [IsMarkovKernel K] in
theorem stationary_positive (π : Measure E) [IsProbabilityMeasure π] (hπ : K.Invariant π)
    (conn : Communicates (entry K)) (j : E) : 0 < π {j} := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < π {i} := by
    by_contra! hz
    have eq : π=0 := Measure.ext_of_singleton (fun i => by simpa using (nonpos_iff_eq_zero.mp (hz i)))
    exact IsProbabilityMeasure.ne_zero π eq
  obtain ⟨u,h⟩ := conn i j
  exact invariant_positive K π hπ hi (reachable_of_walk K u h)

theorem detailed_real_iff (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π] :
    Detailed (entry K) (fun i => π.real {i}) ↔ K.IsReversible π := by
  rw [singleton_iff]
  apply forall_congr' fun i => forall_congr' fun j => ?_
  exact (by rw [ENNReal.toReal_mul,ENNReal.toReal_mul]; rfl :
      (π.real {i}*entry K i j = π.real {j}*entry K j i) ↔
      (π {i}*K i {j}).toReal = (π {j}*K j {i}).toReal).trans
    (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)))

/-- At every state use its stationary mass to scale the reversible weights.
The scaled measure is invariant; domination at the chosen state is equality.
Choosing each endpoint in turn yields detailed balance for the given law. -/
theorem countable_cycle_criterion (π : Measure E) [IsProbabilityMeasure π] (hπ : K.Invariant π)
    (o : E) (conn : Communicates (entry K)) :
    CycleCondition (entry K) ↔ K.IsReversible π := by
  rw [←detailed_real_iff K π]
  constructor
  · intro h
    obtain ⟨w,hw,hd⟩ := (cycle_iff_positive_weight _ (fun _ _ => measureReal_nonneg) o conn).mp h
    let c := fun i => π.real {i}/w i
    have de (i j) : π.real {j} ≤ c i*w j := by
      have nn : 0 ≤ c i := div_nonneg measureReal_nonneg (hw _).le
      have hscale : Detailed (entry K) (fun j => c i*w j) := fun j k => by
        simp only [mul_assoc,hd j k]
      have inv := weighted_invariant K (fun j => mul_nonneg nn (hw j).le) hscale
      have at_i : π {i} ≤ weighted (fun j => c i*w j) {i} := by
        rw [atom,show c i*w i = π.real {i} from div_mul_cancel₀ _ (hw i).ne',ofReal_measureReal]
      have order := dominated_of_atom K _ _ hπ inv i at_i conn
      have hg := ENNReal.toReal_mono (by rw [atom]; exact ENNReal.ofReal_ne_top) (order {j})
      simpa only [measureReal_def,atom,ENNReal.toReal_ofReal (mul_nonneg nn (hw j).le)] using hg
    have same (i j) : c i = c j := le_antisymm ((div_le_iff₀ (hw i)).mpr (de j i)) ((div_le_iff₀ (hw j)).mpr (de i j))
    intro i j
    change π.real {i}*entry K i j = π.real {j}*entry K j i
    rw [←div_mul_cancel₀ (π.real {i}) (hw i).ne',←div_mul_cancel₀ (π.real {j}) (hw j).ne']
    change (c i*w i)*entry K i j = (c j*w j)*entry K j i
    rw [same i j,mul_assoc,mul_assoc,hd]
  · apply detailed_cycle (fun j => ENNReal.toReal_pos (stationary_positive K π hπ conn j).ne' (measure_ne_top π _))

end LeanQueueingTheory.Markov.Reversibility
