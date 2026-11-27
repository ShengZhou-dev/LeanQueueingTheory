import LeanQueueingTheory.Network.ServiceRace
import LeanQueueingTheory.Markov.ServiceFlightStationarity

/-! # Networks of racing residual-work clocks

A population state determines finitely many service clocks and their speeds.
Only the routing step changes population or draws fresh work. The measure at
a random time is distinct from the measure just after a jump.
-/
namespace LeanQueueingTheory.Network.ResidualNetwork
open MeasureTheory Set ProbabilityTheory ServiceBox
open LeanQueueingTheory.Markov
open scoped ENNReal

structure Cell where
  jobs : ℕ
  work : Fin (jobs+1) → WorkLaw
  speed : Ages jobs
  nonneg : ∀ i, 0 ≤ speed i
  active : (running speed).Nonempty

variable {S : Type*}
abbrev State (S : Type*) := S × (ℕ → ℝ)
variable (C : S → Cell)

/-- The first coordinates store the clocks in this cell. The unused tail
has value zero under every event law and every time observation. -/
def pack (x : S) (r : Ages (C x).jobs) : State S :=
  (x,fun k => if h : k < (C x).jobs+1 then r ⟨k,h⟩ else 0)

def read (x : S) (z : ℕ → ℝ) : Ages (C x).jobs := fun k => z k.val

@[simp] theorem read_pack (x : S) (r : Ages (C x).jobs) : read C x (pack C x r).2 = r := by
  ext i
  exact dif_pos i.isLt

variable [MeasurableSpace S]

@[fun_prop] theorem measurable_pack (x : S) : Measurable (pack C x) := by
  apply measurable_const.prodMk
  apply measurable_pi_lambda
  intro k
  by_cases h : k < (C x).jobs+1 <;> simp only [h,dif_pos,dif_neg,not_false_eq_true]
  · exact measurable_pi_apply _
  · exact measurable_const

omit [MeasurableSpace S] in
@[fun_prop] theorem measurable_read (x : S) : Measurable (read C x) :=
  measurable_pi_lambda _ fun k => measurable_pi_apply k.val

noncomputable def elapsed (z : State S) := max (clock (C z.1).speed (read C z.1 z.2)) 0

noncomputable def finish (z : State S) : State S :=
  pack C z.1 (entrance (C z.1).speed (read C z.1 z.2))

def move (z : State S) (t : ℝ) : State S :=
  pack C z.1 (travel (C z.1).speed (read C z.1 z.2) (-t))

variable [Countable S] [MeasurableSingletonClass S]

@[fun_prop] theorem measurable_elapsed : Measurable (elapsed C) :=
  measurable_from_prod_countable_right fun x =>
    (((continuous_clock (C x).speed).measurable.comp (measurable_read C x)).max measurable_const)

@[fun_prop] theorem measurable_finish : Measurable (finish C) :=
  measurable_from_prod_countable_right fun x =>
    (measurable_pack C x).comp ((measurable_entrance (C x).speed).comp (measurable_read C x))

@[fun_prop] theorem measurable_move : Measurable (Function.uncurry (move C)) := by
  let G := fun p : S × ((ℕ → ℝ) × ℝ) => move C (p.1,p.2.1) p.2.2
  have g : Measurable G := by
    apply measurable_from_prod_countable_right
    intro x
    apply (measurable_pack C x).comp
    change Measurable (fun p : (ℕ → ℝ) × ℝ => fun i : Fin ((C x).jobs+1) => p.1 i.val+(C x).speed i*(-p.2))
    exact measurable_pi_lambda _ fun i => ((measurable_pi_apply i.val).comp measurable_fst).add (measurable_const.mul measurable_snd.neg)
  exact g.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

noncomputable def dynamics (K : Kernel (State S) (State S)) [IsMarkovKernel K] :
    ServiceFlight.Model (State S) (State S) where
  duration := elapsed C
  nonneg _ := le_max_right ..
  measurable_duration := measurable_elapsed C
  observe := Function.uncurry (move C)
  measurable_observe := measurable_move C
  jump := K.comap (finish C) (measurable_finish C)
  markov := inferInstance

noncomputable def mixture (w : S → ℝ≥0∞) (M : (x : S) → Measure (Ages (C x).jobs)) : Measure (State S) :=
  Measure.sum fun x => w x • (M x).map (pack C x)

omit [Countable S] [MeasurableSingletonClass S] in
theorem mixture_integral (w : S → ℝ≥0∞) (M : (x : S) → Measure (Ages (C x).jobs))
    {f : State S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂mixture C w M) = ∑' x, w x*(∫⁻ r, f (pack C x r) ∂M x) := by
  simp only [mixture,lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul,lintegral_map hf (measurable_pack ..)]

noncomputable def timeLaw (w : S → ℝ≥0∞) := mixture C w fun x => productLaw (C x).work none false
noncomputable def eventLaw (w : S → ℝ≥0∞) (b : Bool) :=
  mixture C w fun x => clockFlux (C x).speed (C x).work b

theorem event_exits (w : S → ℝ≥0∞) : (eventLaw C w true).map (finish C) = eventLaw C w false := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_finish C),eventLaw,eventLaw,
    mixture_integral C w _ (f := fun z => f (finish C z)) (hf.comp (measurable_finish C)),mixture_integral C w _ hf]
  apply tsum_congr
  intro x
  congr 1
  have H := race_exit (C x).speed (C x).work (C x).nonneg (C x).active
  rw [← H,lintegral_map (f := fun z => f (pack C x z)) (hf.comp (measurable_pack C x)) (measurable_entrance _)]
  apply lintegral_congr
  intro r
  change f (pack C x (entrance (C x).speed (read C x (pack C x r).2))) = _
  rw [read_pack]

theorem stationary_events (w : S → ℝ≥0∞) (K : Kernel (State S) (State S)) [IsMarkovKernel K]
    (route : (eventLaw C w false).bind K = eventLaw C w true) :
    (dynamics C K).jump.Invariant (eventLaw C w true) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have m : Measurable (fun z => ∫⁻ y, f y ∂K z) := hf.lintegral_kernel
  rw [Measure.lintegral_bind (dynamics C K).jump.aemeasurable hf.aemeasurable]
  change (∫⁻ z, (∫⁻ y, f y ∂K (finish C z)) ∂eventLaw C w true) = _
  rw [← lintegral_map m (measurable_finish C),event_exits,← Measure.lintegral_bind K.aemeasurable hf.aemeasurable,route]

end LeanQueueingTheory.Network.ResidualNetwork
