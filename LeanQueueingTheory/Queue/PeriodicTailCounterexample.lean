import LeanQueueingTheory.Queue.GIGITail
import Mathlib.Probability.Distributions.Uniform
import LeanQueueingTheory.Network.PeriodicQuasi

/-! # A periodic FCFS counterexample to the marginal-CGF exponents

Successive gaps are 1, 3, 3 and service always takes 2. A uniform phase
makes the arrival-indexed sequence stationary. Over seven time units the
three jobs arrive at 0, 1, 4 and finish at 2, 4, 6.
-/
namespace LeanQueueingTheory.Queue.PeriodicTailCounterexample
open MeasureTheory ProbabilityTheory Real Set Filter
open LeanQueueingTheory.Probability.LargeDeviations
open scoped Topology ENNReal
noncomputable section
abbrev Ph := Fin 3
def P : Measure Ph := (PMF.uniformOfFintype Ph).toMeasure
instance : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
def U (i : Ph) : ℝ := if i=0 then 1 else 3
def V (_ : Ph) : ℝ := 2
def W (i : Ph) : ℝ := if i=1 then 1 else 0
def arrival : Ph → ℝ := ![0,1,4]
def departure : Ph → ℝ := ![2,4,6]

private theorem integral_phase (f : Ph → ℝ) : (∫ i, f i ∂P) = (f 0+f 1+f 2)/3 := by
  rw [integral_fintype .of_finite]
  simp [measureReal_def,P,PMF.uniformOfFintype_apply,Fin.sum_univ_three]
  ring

theorem phase_stationary : MeasurePreserving (fun i : Ph => i+1) P P := by
  refine ⟨.of_discrete,?_⟩
  apply Measure.ext_of_singleton; intro i
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have pre : (fun i : Ph => i+1) ⁻¹' {i} = {i-1} := by ext j; change j+1=i ↔ j=i-1; exact eq_sub_iff_add_eq.symm
  rw [pre]; simp [P,PMF.uniformOfFintype_apply]

theorem independent_streams : IndepFun (fun i : Ph => fun n : ℕ => U (i+Fin.ofNat 3 n))
    (fun _ : Ph => fun _ : ℕ => (2:ℝ)) P := indepFun_const_right _ _

theorem stable : (∫ i, V i ∂P) < ∫ i, U i ∂P := by rw [integral_phase,integral_phase]; norm_num [U,V,show (2:Ph) ≠ 0 by decide]

theorem recursion (i : Ph) : W (i+1) = max 0 (W i+V i-U i) := by
  fin_cases i <;> norm_num [W,V,U]

theorem calendar (i : Ph) :
    departure i = arrival i + W i + V i ∧
    arrival i + U i = arrival (i+1) + (if i=2 then 7 else 0) ∧
    W (i+1) = max 0 (departure i - (arrival i + U i)) := by
  have a2 : (![0,1,4] : Ph → ℝ) 2 = 4 := rfl
  have d2 : (![2,4,6] : Ph → ℝ) 2 = 6 := rfl
  fin_cases i <;> norm_num [arrival,departure,W,U,V,a2,d2,show (2:Ph) ≠ 1 by decide,show (0:Ph) ≠ 2 by decide,show (1:Ph) ≠ 2 by decide,show (1:Ph)+1=2 by decide,show (2:Ph)+1=0 by decide,show (⟨2,by decide⟩:Ph)=2 by rfl,show (2:Ph) ≠ 0 by decide]

private theorem moments (t : ℝ) : mgf U P (-t) = (exp (-t)+2*exp (-3*t))/3 ∧ mgf V P t = exp (2*t) := by
  simp only [mgf,integral_phase,U,V]
  norm_num [show (2:Ph) ≠ 0 by decide]
  constructor <;> ring_nf

/-- The one-gap calculation has exactly the positive root log 2. -/
theorem marginal_test {t : ℝ} (ht : 0 < t) :
    cgf V P t + cgf U P (-t) < 0 ↔ t < log 2 := by
  have m := moments t
  have p : 0 < (exp (-t)+2*exp (-3*t))/3 := by positivity
  rw [cgf,cgf,m.1,m.2,←Real.log_mul (exp_pos _).ne' p.ne',Real.log_neg_iff (mul_pos (exp_pos _) p),
    ←Real.exp_lt_exp (x := t) (y := log 2),Real.exp_log (by norm_num)]
  have e1 : exp (2*t)*exp (-t) = exp t := by rw [←Real.exp_add]; congr 1; ring
  have e2 : exp (2*t)*exp (-3*t) = (exp t)⁻¹ := by rw [←Real.exp_add,←Real.exp_neg]; congr 1; ring
  have greater := Real.one_lt_exp_iff.mpr ht
  have e : exp (2*t)*((exp (-t)+2*exp (-3*t))/3) = (exp t+2/(exp t))/3 := by
    rw [mul_div_assoc',mul_add,e1,←mul_assoc,mul_comm (exp _) 2,mul_assoc,e2]; ring
  rw [e]
  constructor
  · intro h
    by_contra! ge
    have hh : exp t+2/exp t < 3 := by linarith
    have z := (div_lt_iff₀ (exp_pos t)).mp (show 2/exp t < 3-exp t by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr greater.le) (sub_nonneg.mpr ge)]
  · intro h
    have z := mul_neg_of_pos_of_neg (sub_pos.mpr greater) (sub_neg.mpr h)
    have hh : 2/exp t < 3-exp t := (div_lt_iff₀ (exp_pos t)).mpr (by nlinarith)
    linarith

theorem marginal_root : cgf V P (log 2) + cgf U P (-(log 2)) = 0 ∧ cgf V P (log 2) = 2*log 2 := by
  have e' : exp (-3*log 2) = 1/8 := by
    rw [neg_mul,Real.exp_neg,show (3:ℝ)*log 2 = (3:ℕ)*log 2 by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]; norm_num
  simp only [cgf,(moments _).1,(moments _).2,Real.log_exp,e',Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
  constructor
  · norm_num
    rw [←Real.log_rpow (by norm_num : (0:ℝ)<2),←Real.log_mul (by positivity) (by norm_num)]
    norm_num
  · trivial

theorem actual_waiting_tail : Tendsto (fun q : ℝ => logScale (P {i | q ≤ W i}) q) atTop (𝓝 ⊥) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
  have empty : {i : Ph | q ≤ W i} = ∅ := eq_empty_iff_forall_notMem.mpr (fun i h => by
    change q ≤ W i at h; unfold W at h; split at h <;> linarith)
  simp [empty,logScale,EReal.coe_mul_bot_of_pos (inv_pos.mpr (zero_lt_one.trans hq))]

/-- Actual customers present at a given position in a calendar cycle. -/
def population (u : ℝ) := (Finset.univ.filter (fun i : Ph => arrival i ≤ u ∧ u < departure i)).card

theorem population_le_two (u : ℝ) : population u ≤ 2 := by
  obtain ⟨i,absent⟩ : ∃ i : Ph, ¬(arrival i ≤ u ∧ u < departure i) := by
    by_cases h : u < 4
    · exact ⟨2,fun e => h.not_ge (show 4 ≤ u from e.1)⟩
    · exact ⟨0,fun e => h (lt_trans (show u < 2 from e.2) (by norm_num))⟩
  apply (Finset.card_le_card (t := Finset.univ.erase i) (fun j hj => Finset.mem_erase.mpr
    ⟨fun eq => absent (eq ▸ (Finset.mem_filter.mp hj).2),Finset.mem_univ _⟩)).trans
  simp

def calendar_count (t : ℝ) (w : UnitAddCircle) : ℕ :=
  population (7*Network.PeriodicQuasi.phase (w+((t/7:ℝ):UnitAddCircle)))

private theorem measurable_population : Measurable population := by
  have h (u : ℝ) : population u = ∑ i : Ph, if arrival i ≤ u ∧ u < departure i then (1:ℕ) else 0 := by
    simp [population]
  simp_rw [show population = _ from funext h]
  exact Finset.measurable_fun_sum _ (fun i _ => Measurable.ite
    ((measurableSet_le measurable_const measurable_id).inter (measurableSet_lt measurable_id measurable_const))
    measurable_const measurable_const)

/-- Rotating the uniform calendar phase preserves all joint queue-length laws. -/
theorem calendar_stationary (r : ℝ) :
    volume.map (fun w t => calendar_count (t+r) w) = volume.map (fun w t => calendar_count t w) := by
  have hp : Measurable Network.PeriodicQuasi.phase := measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hf : Measurable (fun w t => calendar_count t w) := measurable_pi_iff.mpr
    (fun t => measurable_population.comp (measurable_const.mul (hp.comp (measurable_id.add measurable_const))))
  have rot := measurePreserving_add_right (volume : Measure UnitAddCircle) ((r/7:ℝ):UnitAddCircle)
  have eq (w t) : calendar_count (t+r) w = calendar_count t (w+((r/7:ℝ):UnitAddCircle)) := by
    simp only [calendar_count,add_div,AddCircle.coe_add]; rw [add_assoc,add_comm ((r/7:ℝ):UnitAddCircle)]
  simp_rw [eq]; exact (rot.map_eq ▸ (Measure.map_map hf rot.measurable)).symm

theorem actual_population_tail {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (phase : Ω → ℝ) :
    Tendsto (fun n : ℕ => logScale (Q {ω | n ≤ population (phase ω)}) n) atTop (𝓝 ⊥) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 2] with n hn
  have empty : {ω | n ≤ population (phase ω)} = ∅ := eq_empty_iff_forall_notMem.mpr (fun ω h => by
    exact hn.not_ge (h.trans (population_le_two _)))
  simp [empty,logScale,EReal.coe_mul_bot_of_pos (inv_pos.mpr (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ)))]

end
end LeanQueueingTheory.Queue.PeriodicTailCounterexample
