import LeanQueueingTheory.ContinuousTime.SamplePath
import Mathlib.Probability.HasLaw

/-! # Queue lengths, residence times and effective utilization (Chapter 3)
Service starts split each customer's half-open lifetime into waiting and service.
The load formulas distinguish admitted traffic from offered traffic.
-/
namespace LeanQueueingTheory.Queue.Performance
open MeasureTheory Set
open LeanQueueingTheory.ContinuousTime

structure ServiceLedger extends SamplePath where
  start : ℕ → ℝ
  arrival_le_start : ∀ n, arrival n ≤ start n
  start_le_departure : ∀ n, start n ≤ departure n

variable (q : ServiceLedger)

/-- Instantaneous occupancy splits into customers waiting and customers in service. -/
theorem population_split (t : ℝ) :
    q.population t = cohortPopulation (q.arrived t) q.arrival q.start t +
      cohortPopulation (q.arrived t) q.start q.departure t := by
  unfold SamplePath.population cohortPopulation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have has := q.arrival_le_start n
  have hsd := q.start_le_departure n
  by_cases ha : q.arrival n ≤ t <;> by_cases hs : q.start n ≤ t <;> by_cases hd : t < q.departure n <;>
    simp [present, Set.indicator, Set.mem_Ico, ha, hs, hd] <;> grind

theorem sojourn_split (n : ℕ) : q.departure n - q.arrival n =
    (q.start n - q.arrival n) + (q.departure n - q.start n) := by ring

/-- Mean sojourn decomposes without an independence assumption. -/
theorem mean_sojourn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W S : Ω → ℝ}
    (hw : Integrable W P) (hs : Integrable S P) :
    ∫ ω, W ω + S ω ∂P = (∫ ω, W ω ∂P) + ∫ ω, S ω ∂P := integral_add hw hs

/-- Throughput as admitted arrivals per time from observed offered and blocked counts. -/
theorem admitted_rate (offered blocked : ℕ) (hb : blocked ≤ offered) {T : ℝ} (hT : 0 < T) :
    ((offered - blocked : ℕ) : ℝ)/T =
      (offered/T) * (1 - (blocked : ℝ)/offered) := by
  rw [Nat.cast_sub hb]
  by_cases ho : offered = 0
  · simp_all
  · field_simp [hT.ne', Nat.cast_ne_zero.mpr ho]

/-- Effective utilization for mean waiting w and mean service time 1/μ. -/
theorem effective_utilization (rate μ w : ℝ) (hμ : 0 < μ) (hw : 0 ≤ w) :
    rate / (1 / (w + 1/μ)) = (rate/μ)*(1+μ*w) := by
  have hpos : 0 < w + 1/μ := add_pos_of_nonneg_of_pos hw (one_div_pos.mpr hμ)
  field_simp [hμ.ne', hpos.ne']
  ring

theorem target_load (rate μ w : ℝ) (hμ : 0 < μ) :
    rate*(w+1/μ) = 1 ↔ rate/μ = 1-rate*w := by
  constructor <;> intro h <;> field_simp [hμ.ne'] at * <;> linarith

/-- The printed linear load-power expression on p. 55 increases from a matched
unit load to load two when the internal resistance and source are both one. -/
theorem linear_load_power_counterexample :
    let speed := fun r : ℝ => 1/(1+r)
    speed 1 * 1 < speed 2 * 2 := by norm_num

/-- For physical load power (current squared times resistance) the matched load
is the unique maximizer, for a positive source and positive internal resistance. -/
theorem matched_load_power {a w r : ℝ} (ha : 0 < a) (hw : 0 < w) (hr : 0 ≤ r) :
    (a/(w+r))^2*r ≤ (a/(w+w))^2*w ∧
    ((a/(w+r))^2*r = (a/(w+w))^2*w ↔ r = w) := by
  have hwr : 0 < w+r := by linarith
  have hww : 0 < w+w := by linarith
  have diff : (a/(w+w))^2*w - (a/(w+r))^2*r = (a*(r-w))^2/(4*w*(w+r)^2) := by
    field_simp
    ring
  have hden : 0 < 4*w*(w+r)^2 := by positivity
  constructor
  · linarith [div_nonneg (sq_nonneg (a*(r-w))) hden.le]
  · constructor
    · intro h
      have hn : (a*(r-w))^2 = 0 := by
        have hz : (a*(r-w))^2/(4*w*(w+r)^2) = 0 := by linarith
        exact (div_eq_zero_iff.mp hz).resolve_right hden.ne'
      rcases mul_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hn) with hz | hz
      · exact (ha.ne' hz).elim
      · linarith
    · rintro rfl
      rfl

/-- In an M/M/1 with the FCFS mean wait, the two proposed operating conditions
do coincide, both at load one half. -/
theorem mm1_matched_operating_point {rate μ : ℝ} (hrate : 0 < rate) (hstable : rate < μ) :
    let w := rate / (μ * (μ-rate))
    (rate * (w + 1/μ) = 1 ↔ 2*rate = μ) ∧ (w = 1/μ ↔ 2*rate = μ) := by
  have hμ : 0 < μ := hrate.trans hstable
  have hd : 0 < μ-rate := sub_pos.mpr hstable
  dsimp
  constructor
  · constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith [mul_self_pos.mpr hμ.ne']
  · constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- Conservation of offered work across classes (course theorem 6.2).
The aggregate blocking fraction is weighted by offered load. -/
theorem multiclass_loss {I : Type*} [Fintype I] (offered blocked : I → ℝ)
    (ht : 0 < ∑ i, offered i) :
    let carried := ∑ i, offered i * (1-blocked i)
    let total := ∑ i, offered i
    (total-carried)/total = (∑ i, offered i*blocked i)/total ∧
      total*((total-carried)/total) = ∑ i, offered i*blocked i := by
  intro carried total
  have h : total - carried = ∑ i, offered i*blocked i := by
    dsimp [total,carried]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h]
  exact ⟨rfl, mul_div_cancel₀ _ ht.ne'⟩

end LeanQueueingTheory.Queue.Performance
