import LeanQueueingTheory.Queue.Performance
import LeanQueueingTheory.ContinuousTime.LittleBoundary

/-! # Utilization from service intervals of admitted customers -/
namespace LeanQueueingTheory.Queue.Performance.ServiceLedger
open ContinuousTime MeasureTheory Set Filter Topology

/-- The arrival ledger stopped at the time each customer enters service. -/
def waitingPath (q : ServiceLedger) : SamplePath :=
  { q.toSamplePath with departure := q.start, arrival_le_departure := q.arrival_le_start }

/-- Mean service duration of the admitted cohort up to the observation horizon. -/
noncomputable def meanService (q : ServiceLedger) (t : ℝ) : ℝ :=
  (∑ i ∈ q.arrived t, (q.departure i - q.start i)) / (q.arrived t).card

theorem waiting_mean (q : ServiceLedger) (t : ℝ) :
    q.waitingPath.meanSojourn t = q.meanSojourn t - q.meanService t := by
  unfold SamplePath.meanSojourn SamplePath.totalSojourn meanService
  change (∑ i ∈ q.arrived t, (q.start i - q.arrival i)) / _ = _ - _
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = (q.departure i - q.arrival i) - _
  ring

/-- The occupied server labels at time `t`. One server is counted once regardless
of its label. Service occupies the half-open interval from start to departure. -/
noncomputable def busyServers {s : ℕ} (q : ServiceLedger) (server : ℕ → Fin s) (t : ℝ) :
    Finset (Fin s) :=
  ((q.arrived t).filter (fun i => t ∈ Ico (q.start i) (q.departure i))).image server

/-- The physical single-job-per-server constraint for the recorded assignments. -/
def Exclusive {s : ℕ} (q : ServiceLedger) (server : ℕ → Fin s) : Prop :=
  ∀ t : ℝ, InjOn server {i | t ∈ Ico (q.start i) (q.departure i)}

theorem busy_count {s : ℕ} (q : ServiceLedger) (server : ℕ → Fin s) (h : q.Exclusive server) (t : ℝ) :
    ((q.busyServers server t).card : ℝ) = q.population t - q.waitingPath.population t := by
  have hi : InjOn server (↑((q.arrived t).filter (fun i => t ∈ Ico (q.start i) (q.departure i))) : Set ℕ) :=
    (h t).mono (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [busyServers, Finset.card_image_of_injOn hi, population_split q t]
  change _ = _ + _ - cohortPopulation (q.arrived t) q.arrival q.start t
  rw [add_sub_cancel_left, cohortPopulation]
  simp only [present, indicator_apply, Finset.sum_boole]

/-- The observed fraction of busy server-time converges to the admitted rate
times mean service duration divided by the number of servers. No independence,
Poisson input or distributional assumption is used. -/
theorem long_run_utilization {s : ℕ} (q : ServiceLedger) (server : ℕ → Fin s)
    (hx : q.Exclusive server) {rate residence service : ℝ}
    (hr : Tendsto q.arrivalRate atTop (𝓝 rate))
    (hm : Tendsto q.meanSojourn atTop (𝓝 residence))
    (hd : Tendsto q.meanService atTop (𝓝 service)) :
    Tendsto (fun T => (∫ t in Ico 0 T, ((q.busyServers server t).card : ℝ)) / ((s : ℝ)*T))
      atTop (𝓝 (rate * service / s)) := by
  have hw : Tendsto q.waitingPath.meanSojourn atTop (𝓝 (residence-service)) := by
    simpa only [funext (q.waiting_mean)] using hm.sub hd
  have hl := (q.little_of_rate_and_mean hr hm).sub (q.waitingPath.little_of_rate_and_mean hr hw)
  have hlim := hl.div_const (s : ℝ)
  rw [show rate*residence - rate*(residence-service) = rate*service by ring] at hlim
  apply hlim.congr
  intro T
  simp only [q.busy_count server hx, integral_sub (q.integrableOn_population T)
    (q.waitingPath.integrableOn_population T)]
  change (_ / T - _ / T) / (s : ℝ) = (q.area T - q.waitingPath.area T) / _
  rw [← sub_div, div_div, mul_comm T]

/-- Admission and finite capacity constrain the limiting carried work. -/
theorem carried_load_le_capacity {s : ℕ} (q : ServiceLedger) (server : ℕ → Fin s)
    (hx : q.Exclusive server) {rate residence service : ℝ}
    (hr : Tendsto q.arrivalRate atTop (𝓝 rate)) (hm : Tendsto q.meanSojourn atTop (𝓝 residence))
    (hd : Tendsto q.meanService atTop (𝓝 service)) : rate*service ≤ s := by
  have hs : 0 < s := Fin.pos (server 0)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hu := q.long_run_utilization server hx hr hm hd
  suffices rate*service / s ≤ 1 by simpa using (div_le_iff₀ hs').mp this
  apply le_of_tendsto hu
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  apply (div_le_iff₀ (mul_pos hs' hT)).mpr
  rw [one_mul]
  have hi : IntegrableOn (fun t => ((q.busyServers server t).card : ℝ)) (Ico 0 T) := by
    simp_rw [q.busy_count server hx]
    exact (q.integrableOn_population T).sub (q.waitingPath.integrableOn_population T)
  have hj : IntegrableOn (fun _ : ℝ => (s : ℝ)) (Ico 0 T) :=
    integrableOn_const (by simp [Real.volume_Ico])
  calc
    _ ≤ ∫ _ in Ico 0 T, (s : ℝ) := integral_mono hi hj (fun t => by
      change ((q.busyServers server t).card : ℝ) ≤ (s : ℝ)
      exact Nat.cast_le.mpr ((Finset.card_le_univ (q.busyServers server t)).trans_eq (Fintype.card_fin s)))
    _ = _ := by simp [Real.volume_real_Ico, hT.le, mul_comm]

end LeanQueueingTheory.Queue.Performance.ServiceLedger
