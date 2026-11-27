import LeanQueueingTheory.Queue.ServiceEpoch
import LeanQueueingTheory.Markov.MarkedChain
import Mathlib.Probability.StrongLaw

/-! # A first-empty M/G/1 busy period on consecutive marked services

A mark contains both the duration and the arrivals during that service. Once
the population is zero the clock stops. Negative mean customer drift makes
this stopped clock eventually constant for every finite initial population.
-/
namespace LeanQueueingTheory.Queue.BusyService
open MeasureTheory ProbabilityTheory Filter Set Markov Probability.IidSequence
open scoped Topology NNReal ENNReal

abbrev Mark := ℝ≥0 × ℕ
abbrev Path := ℕ → Mark
abbrev State := ℕ × ℝ≥0
noncomputable abbrev inputs (J : Measure Mark) := Measure.infinitePi (fun _ : ℕ => J)

def step (v : State) (a : Mark) : State :=
  if v.1=0 then v else (v.1-1+a.2,v.2+a.1)

def run (n : ℕ) (v : State) (w : Path) : State := MarkedChain.after step n v w

theorem run_last (n : ℕ) (v : State) (w : Path) : run (n+1) v w=step (run n v w) (w n) :=
  MarkedChain.after_succ_last ..

theorem measurable_run (n : ℕ) : Measurable (fun p : State × Path => run n p.1 p.2) := by
  have hstep : Measurable (fun p : State × Mark => step p.1 p.2) :=
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const) measurable_fst
      ((((measurable_fst.comp measurable_fst).sub_const 1).add (measurable_snd.comp measurable_snd) ).prodMk
        ((measurable_snd.comp measurable_fst).add (measurable_fst.comp measurable_snd)))
  induction n with
  | zero => exact measurable_fst
  | succ n ih => simp_rw [run_last]; exact hstep.comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

theorem run_at (n : ℕ) (v : State) : Measurable (run n v) :=
  (measurable_run n).comp (measurable_const.prodMk measurable_id)

theorem clock_shift (n i : ℕ) (t : ℝ≥0) (w : Path) :
    run n (i,t) w=((run n (i,0) w).1,t+(run n (i,0) w).2) := by
  induction n with
  | zero => simp [run,MarkedChain.after]
  | succ n ih =>
    rw [run_last,run_last,ih]; simp [step]; split_ifs <;> simp [add_assoc]

theorem stays_empty (m : ℕ) (v : State) (w : Path) (empty : (run m v w).1=0) :
    ∀ n ≥ m,run n v w=run m v w := by
  intro n hn; induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [run_last,ih,step,if_pos empty]

def drift (a : Mark) : ℝ := (a.2:ℝ)-1

theorem eventually_empty (J : Measure Mark) [IsProbabilityMeasure J]
    (hi : Integrable drift J) (neg : ∫ a,drift a ∂J < 0) (i : ℕ) :
    ∀ᵐ w ∂inputs J,∃ n,(run n (i,0) w).1=0 := by
  let X (k : ℕ) (w : Path):=drift (w k)
  have hm : Measurable drift := by unfold drift; fun_prop
  have law (k : ℕ) : HasLaw (fun w : Path => w k) J (inputs J) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => J) k).hasLaw
  have hl (k : ℕ) : HasLaw (X k) (J.map drift) (inputs J) := (show HasLaw drift (J.map drift) J from ⟨hm.aemeasurable,rfl⟩).comp (law k)
  have int : Integrable (X 0) (inputs J) := (law 0).measurePreserving (measurable_pi_apply 0) |>.integrable_comp_of_integrable hi
  have ind : iIndepFun X (inputs J) := iIndepFun_infinitePi (fun _ => hm)
  have ll:=strong_law_ae_real X int (fun _ _ ne => ind.indepFun ne) (fun k => (hl k).identDistrib (hl 0))
  have avg : ∫ w,X 0 w ∂inputs J=∫ a,drift a ∂J := (law 0).integral_comp hm.aestronglyMeasurable
  rw [avg] at ll
  filter_upwards [ll] with w hw
  have net : Tendsto (fun n => ∑ k ∈ Finset.range n,drift (w k)) atTop atBot := by
    apply (tendsto_natCast_atTop_atTop.atTop_mul_neg neg hw).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  by_contra! active
  have height (n : ℕ) : ((run n (i,0) w).1:ℝ)=i+∑ k ∈ Finset.range n,drift (w k) := by
    induction n with
    | zero => simp [run,MarkedChain.after]
    | succ n ih =>
      rw [run_last,step,if_neg (active n),Finset.sum_range_succ,←add_assoc,←ih]
      simp [drift,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (active n))]; ring
  obtain ⟨n,hn⟩:=(net.eventually (eventually_lt_atBot (-(i:ℝ)))).exists
  have nn : 0≤((run n (i,0) w).1:ℝ) := Nat.cast_nonneg _
  linarith [height n]

/-- The path supremum agrees with the clock stopped on its first visit to zero. -/
noncomputable def duration (i : ℕ) (w : Path) : ℝ≥0 :=
  (⨆ n : ℕ, ((run n (i,0) w).2:ℝ≥0∞)).toNNReal

theorem measurable_duration (i : ℕ) : Measurable (duration i) :=
  ENNReal.measurable_toNNReal.comp (Measurable.iSup (fun n => (measurable_snd.comp (run_at n (i,0))).coe_nnreal_ennreal))

theorem clock_mono (v : State) (w : Path) : Monotone (fun n => (run n v w).2) := by
  apply monotone_nat_of_le_succ; intro n
  rw [run_last]; unfold step; split_ifs <;> simp

theorem duration_at_empty (i m : ℕ) (w : Path) (empty : (run m (i,0) w).1=0) :
    duration i w=(run m (i,0) w).2 := by
  have eq : (⨆ n : ℕ,((run n (i,0) w).2:ℝ≥0∞))=((run m (i,0) w).2:ℝ≥0∞) := by
    apply le_antisymm (iSup_le fun n => ?_) (le_iSup _ m)
    rcases le_total n m with le|le
    · exact_mod_cast clock_mono (i,0) w le
    · rw [stays_empty m _ w empty n le]
  simp [duration,eq]

end LeanQueueingTheory.Queue.BusyService
