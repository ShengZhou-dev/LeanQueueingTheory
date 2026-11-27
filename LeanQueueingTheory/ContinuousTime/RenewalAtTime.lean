import LeanQueueingTheory.ContinuousTime.BlackwellRenewal
import LeanQueueingTheory.ContinuousTime.RenewalReward

/-! # The interval containing a deterministic horizon in an ordinary renewal

The joint measure of elapsed age and containing gap is the product of the
reflected renewal measure and the gap law, restricted to positions inside
the gap. The proof partitions actual sample paths by their renewal count.
-/
namespace LeanQueueingTheory.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal

namespace Epochs

theorem containing_iff (e : Epochs) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    e.count t = n ↔ e.boundary n ≤ t ∧ t < e.time n := by
  cases n with
  | zero => simp [boundary, ht, ← e.count_le]
  | succ n =>
    change e.count t = n+1 ↔ e.time n ≤ t ∧ t < e.time (n+1)
    rw [← not_lt (a := t) (b := e.time n), ← e.count_le, ← e.count_le]
    omega

end Epochs
namespace Renewal.DelayedStream
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DelayedStream P μ μ)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem measurable_age (t : ℝ) : Measurable (fun ω => (S.epochs ω).age t) := by
  simp_rw [Epochs.age_eq]
  apply measurable_const.sub
  exact (measurable_from_prod_countable_right (f := fun z : ℕ × Ω => (S.epochs z.2).boundary z.1)
    (fun n => by cases n with
                 | zero => exact measurable_const
                 | succ j => exact S.measurable_epochs j)).comp
    ((Epochs.measurable_count S.measurable_epochs (measurable_const (a := t))).prodMk measurable_id)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem measurable_residual (t : ℝ) : Measurable (fun ω => (S.epochs ω).residualLifetime t) := by
  apply Measurable.sub _ measurable_const
  exact (measurable_from_prod_countable_right (f := fun z : ℕ × Ω => (S.epochs z.2).time z.1)
    S.measurable_epochs).comp
    ((Epochs.measurable_count S.measurable_epochs (measurable_const (a := t))).prodMk measurable_id)

private def start (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, S.gap i ω

private theorem mark_law (n : ℕ) : HasLaw (fun ω => (S.start n ω, S.gap n ω))
    ((epochWithOrigin μ n).prod μ) P := by
  have hgap (i : ℕ) : HasLaw (S.gap i) μ P := by cases i with
    | zero => exact S.first
    | succ j => exact S.later j
  have hstart : HasLaw (S.start n) (epochWithOrigin μ n) P := by
    cases n with
    | zero => exact ⟨measurable_const.aemeasurable, by change P.map (fun _ => (0:ℝ)) = Measure.dirac 0; simp⟩
    | succ j => exact epoch_hasLaw μ S.gap S.independent hgap j
  have hi := S.independent.indepFun_finsetSum_of_notMem₀ (fun i => (S.measurable_gap i).aemeasurable)
    (Finset.notMem_range_self (n := n))
  have he : (∑ i ∈ Finset.range n, S.gap i) = S.start n := by ext; simp [start]
  rw [he] at hi
  exact hi.hasLaw_prod hstart (hgap n)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
private theorem boundary_eq_start (n : ℕ) : (fun ω => (S.epochs ω).boundary n) =ᵐ[P] S.start n := by
  cases n with
  | zero => exact ae_of_all _ fun _ => by simp [Epochs.boundary, start]
  | succ j => exact S.cumulative j

/-- Exact prelimit joint law of age and total length, with an epoch at the
horizon counted as the start of the next interval. -/
theorem containing_law {t : ℝ} (ht : 0 ≤ t) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    P {ω | ((S.epochs ω).age t, (S.epochs ω).age t + (S.epochs ω).residualLifetime t) ∈ A} =
      ((lagMeasure (visits μ) t).prod μ) (A ∩ EquilibriumInterval.region) := by
  let N := fun ω => (S.epochs ω).count t
  let Z := fun ω => ((S.epochs ω).age t, (S.epochs ω).age t + (S.epochs ω).residualLifetime t)
  let E := fun n => {ω | N ω = n ∧ Z ω ∈ A}
  have hmN : Measurable N := Epochs.measurable_count S.measurable_epochs measurable_const
  have hmZ : Measurable Z := (S.measurable_age t).prodMk ((S.measurable_age t).add (S.measurable_residual t))
  have em (n : ℕ) : MeasurableSet (E n) := (hmN (measurableSet_singleton n)).inter (hmZ hA)
  have dis : Pairwise (fun n k => Disjoint (E n) (E k)) := by
    intro n k hnk
    exact disjoint_left.mpr fun _ hn hk => hnk (hn.1.symm.trans hk.1)
  have hreg : MeasurableSet EquilibriumInterval.region :=
    (measurableSet_le measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  let T := fun z : ℝ × ℝ => (t-z.1,z.2)
  have hmT : Measurable T := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hn (n) : P (E n) = ((epochWithOrigin μ n).prod μ) (T ⁻¹' (A ∩ EquilibriumInterval.region)) := by
    refine Eq.trans ?_ ((S.mark_law n).measure_eq (p := fun z => T z ∈ A ∩ EquilibriumInterval.region) (hmT (hA.inter hreg)))
    apply measure_congr
    filter_upwards [S.boundary_eq_start n, S.cumulative n] with ω prev finish
    simp only [Finset.sum_range_succ] at finish
    change (S.epochs ω).time n = S.start n ω + S.gap n ω at finish
    have seg : N ω = n ↔ 0 ≤ t-S.start n ω ∧ t-S.start n ω < S.gap n ω := by
      rw [show N ω = (S.epochs ω).count t from rfl, Epochs.containing_iff _ ht, prev, finish]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    have pos (he : N ω = n) : Z ω = T (S.start n ω,S.gap n ω) := by
      change ((S.epochs ω).age t, (S.epochs ω).age t + ((S.epochs ω).time (N ω)-t)) = _
      rw [Epochs.age_eq, show (S.epochs ω).count t = n from he, he, prev, finish]
      dsimp [T]
      ring_nf
    apply propext
    change (N ω = n ∧ Z ω ∈ A) ↔ T (S.start n ω,S.gap n ω) ∈ A ∧
      (0 ≤ t-S.start n ω ∧ t-S.start n ω < S.gap n ω)
    constructor
    · intro H; exact ⟨pos H.1 ▸ H.2, seg.mp H.1⟩
    · intro H; exact ⟨seg.mpr H.2, (pos (seg.mpr H.2)).symm ▸ H.1⟩
  have union : {ω | Z ω ∈ A} = ⋃ n : ℕ, E n := by ext; simp [E]
  change P {ω | Z ω ∈ A} = _
  rw [union, measure_iUnion dis em]
  simp_rw [hn]
  rw [← Measure.sum_apply _ (hmT (hA.inter hreg)), ← Measure.prod_sum_left,
    ← Measure.map_apply hmT (hA.inter hreg)]
  have mp := Measure.map_prod_map (visits μ) μ (f := fun x : ℝ => t-x) (g := id)
    (by fun_prop) measurable_id
  simpa only [Measure.map_id, lagMeasure, visits, T, Prod.map_def, id_eq] using (congrArg (fun M : Measure (ℝ × ℝ) =>
    M (A ∩ EquilibriumInterval.region)) mp).symm

end Renewal.DelayedStream
end LeanQueueingTheory.ContinuousTime
