import LeanQueueingTheory.Network.NegativeCustomers
import LeanQueueingTheory.Markov.BoundedEvents
import LeanQueueingTheory.Markov.UniformizedGrid

/-! # Population kernels for batch removals, triggers and resets

An arriving signal carries its removal size, trigger destination or reset
draw. A single external or service event can send a finite routed sequence
of signals. The law of the marks is specified independently of the current
queue state. Triggers act only on a nonempty source; a self-transfer is
recordable but preserves the population. -/
namespace LeanQueueingTheory.Network.Signals
open MeasureTheory ProbabilityTheory Markov
open scoped NNReal ENNReal
variable {I : Type*} [DecidableEq I]

inductive Action (I : Type*) where
  | arrive (i : I)
  | remove (i : I) (k : ℕ)
  | trigger (i j : I)
  | reset (i : I) (draw : ℕ)
  deriving DecidableEq

def applyAction (n : I → ℕ) : Action I → I → ℕ
  | .arrive i => addCustomer n i
  | .remove i k => Function.update n i (n i-k)
  | .trigger i j => if n i=0 then n else addCustomer (removeCustomer n i) j
  | .reset i k => if n i=0 then Function.update n i k else n

def itinerary (n : I → ℕ) (a : List (Action I)) := a.foldl applyAction n

theorem itinerary_append (n : I → ℕ) (a b : List (Action I)) :
    itinerary n (a++b) = itinerary (itinerary n a) b := List.foldl_append

theorem remove_population (n : I → ℕ) (i : I) (k : ℕ) :
    applyAction n (.remove i k) i = n i - min (n i) k := by
  simp only [applyAction,Function.update_self]; omega

theorem trigger_same (n : I → ℕ) (i : I) : applyAction n (.trigger i i) = n := by
  by_cases h : n i=0
  · simp [applyAction,h]
  · simp [applyAction,h,restore n (Nat.pos_of_ne_zero h)]

theorem trigger_destination (n : I → ℕ) {i j : I} (h : i≠j) (active : 0<n i) :
    applyAction n (.trigger i j) i = n i-1 ∧ applyAction n (.trigger i j) j = n j+1 := by
  simp [applyAction,active.ne',addCustomer,removeCustomer,Function.update,h,Ne.symm h]

theorem reset_nonempty (n : I → ℕ) {i : I} (h : 0<n i) (k : ℕ) :
    applyAction n (.reset i k) = n := if_neg h.ne'

variable [Fintype I]
noncomputable def markKernel {J : Type*} (μ : PMF J) (f : (I → ℕ) → J → I → ℕ) : Kernel (I → ℕ) (I → ℕ) where
  toFun n := (μ.map (f n)).toMeasure
  measurable' := measurable_of_countable _
instance {J : Type*} (μ : PMF J) (f : (I → ℕ) → J → I → ℕ) : IsMarkovKernel (markKernel μ f) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))⟩

noncomputable def removal (i : I) (sizes : PMF ℕ) :=
  markKernel sizes (fun n k => applyAction n (.remove i k))
noncomputable def triggering (i : I) (route : PMF I) :=
  markKernel route (fun n j => applyAction n (.trigger i j))
noncomputable def resetting (i : I) (draw : PMF ℕ) :=
  markKernel draw (fun n k => applyAction n (.reset i k))

theorem removal_empty (i : I) (sizes : PMF ℕ) (n : I → ℕ) (h : n i=0) :
    removal i sizes n = Measure.dirac n := by
  have e : (fun k => applyAction n (.remove i k)) = (fun _ : ℕ => n) := by
    ext k j; by_cases hj : j=i <;> simp [applyAction,Function.update,h,hj]
  change (sizes.map (fun k => applyAction n (.remove i k))).toMeasure = _
  rw [e,←PMF.toMeasure_map _ sizes measurable_const,Measure.map_const]; simp

theorem reset_empty (i : I) (draw : PMF ℕ) (n : I → ℕ) (h : n i=0) :
    (resetting i draw n).map (fun m => m i) = draw.toMeasure := by
  change ((draw.map _).toMeasure).map _ = _
  rw [PMF.toMeasure_map _ _ (measurable_pi_apply i),PMF.map_comp]
  have e : ((fun m : I → ℕ => m i) ∘ (fun k => applyAction n (.reset i k))) = id := by
    ext k; simp [applyAction,h]
  rw [e,PMF.map_id]

/-- The third family of clocks consists of independent exponential
service opportunities; at an empty source a tick changes no queue. -/
inductive Clock (I : Type*) where
  | positive (i : I)
  | signal (i : I)
  | service (i : I)
  deriving DecidableEq, Fintype

structure Model (I : Type*) where
  rate : Clock I → ℝ≥0
  signalMarks : I → PMF (List (Action I))
  completionMarks : I → PMF (List (Action I))

namespace Model
variable (M : Model I)

noncomputable def selection : BoundedEvents Unit (Clock I) where
  rate _ := M.rate
  move _ _ := ()
  speed := 1+∑ c, M.rate c
  positive := by positivity
  bound _ := le_add_self

noncomputable def choice (n : I → ℕ) : Option (Clock I) → PMF (I → ℕ)
  | none => PMF.pure n
  | some (.positive i) => PMF.pure (addCustomer n i)
  | some (.signal i) => (M.signalMarks i).map (itinerary n)
  | some (.service i) => if n i=0 then PMF.pure n else (M.completionMarks i).map (itinerary (removeCustomer n i))

noncomputable def row (n : I → ℕ) := (M.selection.labels ()).bind (M.choice n)
noncomputable def kernel : Kernel (I → ℕ) (I → ℕ) where
  toFun n := (M.row n).toMeasure
  measurable' := measurable_of_countable _
instance : IsMarkovKernel M.kernel := ⟨fun n => inferInstanceAs (IsProbabilityMeasure (M.row n).toMeasure)⟩

theorem step_probability (n m : I → ℕ) :
    M.kernel n {m} = ∑' c, M.selection.labels () c * M.choice n c m := by
  change (M.row n).toMeasure {m} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),row,PMF.bind_apply]

theorem time_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} (clock : ContinuousTime.IsPoissonProcess N M.selection.speed P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (h0 : t 0=0) (n : I → ℕ) (D : List (Set (I → ℕ))) :
    (P.prod (RandomMapChain.law M.kernel)) {z | ∀ j (h : j<D.length),
      Uniformization.path N n (t (j+1)) z ∈ D[j]} =
      Uniformization.cylinderProbability M.kernel (fun j => Probability.Poisson.countLaw M.selection.speed
        (t (j+1)-t j)) n D := Uniformization.path_grid M.kernel clock t ht h0 n D

end Model
end LeanQueueingTheory.Network.Signals
