import LeanQueueingTheory.Network.ResidualNetwork

/-! # Invariance of the residual-work process under routing balance -/
namespace LeanQueueingTheory.Network.ResidualNetwork
open MeasureTheory Set ProbabilityTheory ServiceBox
open LeanQueueingTheory.Markov
open scoped ENNReal
variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
variable (C : S → Cell)

theorem time_occupation (w : S → ℝ≥0∞) {f : State S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, (∫⁻ u in Ico 0 (elapsed C z), f (move C z u)) ∂eventLaw C w true) =
      ∫⁻ y, f y ∂timeLaw C w := by
  have m : Measurable fun z => ∫⁻ u in Ico 0 (elapsed C z), f (move C z u) := by
    simp_rw [← lintegral_indicator measurableSet_Ico]
    let D := {p : State S × ℝ | 0 ≤ p.2 ∧ p.2 < elapsed C p.1}
    have md : MeasurableSet D := (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_elapsed C).comp measurable_fst))
    exact Measurable.lintegral_prod_right' (f := D.indicator (fun p => f (move C p.1 p.2)))
      ((hf.comp (measurable_move C)).indicator md)
  rw [eventLaw,timeLaw,mixture_integral C w _ m,mixture_integral C w _ hf]
  apply tsum_congr
  intro x
  congr 1
  rw [race_occupation _ _ (C x).nonneg (C x).active (f := fun r => f (pack C x r)) (hf.comp (measurable_pack C x))]
  apply lintegral_congr
  intro r
  change (∫⁻ u in Ico 0 (max (clock (C x).speed (read C x (pack C x r).2)) 0),
    f (pack C x (travel (C x).speed (read C x (pack C x r).2) (-u)))) = _
  rw [read_pack, ← restrict_Ioo_eq_restrict_Ico]
  by_cases hc : 0 ≤ clock (C x).speed r
  · rw [max_eq_left hc]
  · simp [max_eq_right (le_of_not_ge hc),Ioo_eq_empty (not_lt.mpr (le_of_not_ge hc))]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem move_add (z : State S) (a b : ℝ) : move C (move C z a) b = move C z (a+b) := by
  rcases z with ⟨x,r⟩
  change pack C x (travel (C x).speed (read C x (pack C x (travel (C x).speed (read C x r) (-a))).2) (-b)) = pack C x (travel (C x).speed (read C x r) (-(a+b)))
  rw [read_pack]
  congr 1
  ext i
  dsimp [travel]
  ring

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem finish_move (z : State S) (u : ℝ) : finish C (move C z u) = finish C z := by
  rcases z with ⟨x,r⟩
  change pack C x (entrance (C x).speed (read C x (pack C x (travel (C x).speed (read C x r) (-u))).2)) = pack C x (entrance (C x).speed (read C x r))
  rw [read_pack,entrance_travel _ (C x).active]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem elapsed_move (z : State S) (u : ℝ) (hu : u ∈ Ico 0 (elapsed C z)) :
    elapsed C (move C z u) = elapsed C z - u := by
  rcases z with ⟨x,r⟩
  let d := clock (C x).speed (read C x r)
  have hp : 0 < max d 0 := hu.1.trans_lt hu.2
  have hd : 0 < d := by simpa only [lt_max_iff,lt_self_iff_false,or_false] using hp
  have h : u < d := by simpa only [elapsed,max_eq_left hd.le,d] using hu.2
  change max (clock (C x).speed (read C x (pack C x _).2)) 0 = max d 0-u
  rw [read_pack,clock_travel _ (C x).active,max_eq_left hd.le]
  change max (d + -u) 0 = d-u
  rw [← sub_eq_add_neg,max_eq_left (sub_nonneg.mpr h.le)]

theorem future_shift (K : Kernel (State S) (State S)) [IsMarkovKernel K] {f : State S → ℝ≥0∞}
    (hf : Measurable f) (z : State S) {u : ℝ} (hu : u ∈ Ico 0 (elapsed C z)) (t : ℝ) :
    ServiceFlight.future (dynamics C K) f (z,t+u) = ServiceFlight.future (dynamics C K) f (move C z u,t) := by
  rw [ServiceFlight.future_equation _ hf,ServiceFlight.future_equation _ hf]
  change (if t+u < elapsed C z then f (move C z (t+u)) else
    ∫⁻ y, ServiceFlight.future (dynamics C K) f (y,t+u-elapsed C z) ∂K (finish C z)) =
    if t < elapsed C (move C z u) then f (move C (move C z u) t) else
    ∫⁻ y, ServiceFlight.future (dynamics C K) f (y,t-elapsed C (move C z u)) ∂K (finish C (move C z u))
  simp only [finish_move,elapsed_move C z u hu,lt_sub_iff_add_lt,move_add,add_comm u t,
    show t-(elapsed C z-u) = t+u-elapsed C z by ring]

/-- Starting directly from the product of equilibrium work distributions,
the minimal process has the same time law at each deterministic horizon. -/
theorem stationary (w : S → ℝ≥0∞) (K : Kernel (State S) (State S)) [IsMarkovKernel K]
    [IsFiniteMeasure (eventLaw C w true)] (route : (eventLaw C w false).bind K = eventLaw C w true)
    {f : State S → ℝ≥0∞} (hf : Measurable f) (bound : ∀ z, f z ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ z, ServiceFlight.future (dynamics C K) f (z,t) ∂timeLaw C w) = ∫⁻ z, f z ∂timeLaw C w := by
  let M := dynamics C K
  have H := ServiceFlight.stationary M _ (stationary_events C w K route) hf bound ht
  have m : Measurable fun z => ServiceFlight.future M f (z,t) :=
    (ServiceFlight.measurable_future M hf).comp (measurable_id.prodMk measurable_const)
  rw [← time_occupation C w m, ← time_occupation C w hf]
  apply Eq.trans _ H
  apply lintegral_congr
  intro z
  apply setLIntegral_congr_fun measurableSet_Ico
  exact fun u hu => (future_shift C K hf z hu t).symm

end LeanQueueingTheory.Network.ResidualNetwork
