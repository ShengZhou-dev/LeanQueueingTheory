import LeanQueueingTheory.Network.ServiceCenters

/-! # From local service rules to the mixed-network stationary process -/
namespace LeanQueueingTheory.Network.BCMP.ServiceOrder.Component
open MeasureTheory ProbabilityTheory ServiceBox ResidualNetwork
open scoped ENNReal NNReal

variable {A : Component}

/-- A multiplier on each service or arrival clock. An always-running
self-routing exponential clock can be added for configurations with no jobs. -/
structure Speeds (A : Component) where
  multiplier : ∀ x, A.Slot x → ℝ≥0
  active : ∀ x, ∃ j, 0 < A.rate x j * multiplier x j

namespace Speeds
variable (V : Speeds A)

noncomputable def number (x : A.Config) : A.Slot x ≃ Fin ((Fintype.card (A.Slot x)-1)+1) :=
  Fintype.equivFinOfCardEq <| by
    have h := Fintype.card_pos_iff.mpr (V.active x).nonempty
    omega

noncomputable def cell (x : A.Config) : Cell where
  jobs := Fintype.card (A.Slot x)-1
  work j := A.work x ((V.number x).symm j)
  speed j := (A.rate x ((V.number x).symm j) * V.multiplier x ((V.number x).symm j) : ℝ≥0)
  nonneg _ := NNReal.coe_nonneg _
  active := by
    obtain ⟨j,hj⟩ := V.active x
    refine ⟨V.number x j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simpa only [Equiv.symm_apply_apply,NNReal.coe_pos] using hj

noncomputable def mark (x : A.Config) := (A.tag x).trans (V.number x).toEmbedding

private noncomputable def keep (s : Side) (u : A.ports.Gap) :=
  (A.survivors s u).trans (V.number (A.ports.fill s u).1).toEmbedding

private theorem kept_law (s : Side) (u : A.ports.Gap) (i : A.Keep u.1) :
    let e := A.ports.fill s u
    slotLaw (V.cell e.1).work (some (V.mark e.1 e.2)) (decide (s = .admission)) (V.keep s u i) =
      (A.work u.1 (A.retain u.1 i)).residual := by
  let e := A.ports.fill s u
  let j := A.survivors s u i
  change (if some (V.number e.1 (A.tag e.1 e.2)) = some (V.number e.1 j) then
    if decide (s = .admission) then (A.work e.1 ((V.number e.1).symm (V.number e.1 j))).law else Measure.dirac 0
    else (A.work e.1 ((V.number e.1).symm (V.number e.1 j))).residual) = _
  have he : (some (V.number e.1 (A.tag e.1 e.2)) = some (V.number e.1 j)) = (A.tag e.1 e.2 = j) := by simp
  rw [Equiv.symm_apply_apply]
  by_cases hh : A.tag e.1 e.2 = j
  · rw [if_pos (he.mpr hh)]
    have law := A.survivor_law s u i
    dsimp only at law
    rw [if_pos hh] at law
    cases s <;> exact law
  · rw [if_neg (fun eq => hh (he.mp eq))]
    have law := A.survivor_law s u i
    dsimp only at law
    rw [if_neg hh] at law
    exact law

private theorem draw_law (u : A.ports.Gap) :
    let e := A.ports.fill .admission u
    ∀ t, t ∉ Set.range (V.keep .admission u) → ((V.cell e.1).work t).law =
      slotLaw (V.cell e.1).work (some (V.mark e.1 e.2)) true t := by
  let e := A.ports.fill .admission u
  dsimp only
  intro t
  obtain ⟨a,rfl⟩ := (V.number e.1).surjective t
  intro absent
  have h := A.new_law u a (fun ⟨i,eq⟩ => absent ⟨i,congrArg (V.number e.1) eq⟩)
  change (A.work e.1 ((V.number e.1).symm (V.number e.1 a))).law = (if some (V.number e.1 (A.tag e.1 e.2)) = some (V.number e.1 a) then
    (A.work e.1 ((V.number e.1).symm (V.number e.1 a))).law
    else (A.work e.1 ((V.number e.1).symm (V.number e.1 a))).residual)
  rw [Equiv.symm_apply_apply]
  by_cases eq : A.tag e.1 e.2 = a
  · rw [if_pos (congrArg (fun z => some (V.number e.1 z)) eq)]
  · rw [if_neg (fun hh => eq ((V.number e.1).injective (Option.some.inj hh)))]
    dsimp only at h
    rw [if_neg eq] at h
    exact h.symm

private def via {X Y : Type*} (q : X ≃ Y) {F : Y → Sort*} (f : ∀ x, F (q x)) (y : Y) : F y :=
  q.apply_symm_apply y ▸ f (q.symm y)

noncomputable def physical : A.ports.Physical V.cell where
  tag := V.mark
  idle x j h := by
    obtain ⟨a,rfl⟩ := (V.number x).surjective j
    have hz := A.idle x a (fun ⟨b,hb⟩ => h ⟨b,congrArg (V.number x) hb⟩)
    simp [cell,hz]
  transfer := by
    refine via (A.ports.fill .completion) ?_
    intro u
    rw [show A.ports.origin (A.ports.fill .completion u) = u from (A.ports.fill .completion).symm_apply_apply u]
    intro l r
    let b : A.ports.Gap := ⟨u.1,l,r⟩
    exact Transfer.splice (V.keep .completion u) (V.keep .admission b)
      (fun i => (V.kept_law .completion u i).trans (V.kept_law .admission b i).symm) (V.draw_law b)

/-- Ordinary weight times the population potential. Its constant scale
may supply the reciprocal normalizer. -/
noncomputable def populationWeight (A : Component) (h : A.Config → ℝ≥0∞) (x : A.Config) :=
  h x * A.weight x

/-- The two ways of inserting a class into the same configuration must
give the same population multiplier. This permits fixed closed populations. -/
def Compatible (h : A.Config → ℝ≥0∞) (b : A.Config → A.Label → ℝ≥0∞) :=
  ∀ s (u : A.ports.Gap), let e := A.ports.fill s u
    h e.1 * (V.multiplier e.1 (A.tag e.1 e.2) : ℝ≥0∞) = b u.1 u.2.1

private theorem combine {h a v m b w θ p : ℝ≥0∞} (ha : a*v=w*θ*p) (hb : h*m=b) :
    h*a*(v*m)=(b*w)*θ*p := by
  calc
    _ = (h*m)*(a*v) := by ac_rfl
    _ = _ := by rw [ha,hb]; ac_rfl

theorem factors (h : A.Config → ℝ≥0∞) (b : A.Config → A.Label → ℝ≥0∞)
    (H : V.Compatible h b) : A.ports.Factors (fun k => A.traffic k)
      (fun x k => b x k * A.weight x) (V.physical.mass (populationWeight A h)) := by
  intro s u
  let e := A.ports.fill s u
  change (h e.1 * A.weight e.1) * ENNReal.ofReal ((A.rate e.1 ((V.number e.1).symm
    (V.number e.1 (A.tag e.1 e.2))) * V.multiplier e.1 ((V.number e.1).symm
    (V.number e.1 (A.tag e.1 e.2))) : ℝ≥0) : ℝ) = _
  rw [Equiv.symm_apply_apply,ENNReal.ofReal_coe_nnreal,ENNReal.coe_mul]
  exact combine (A.adjacent s u) (H s u)

variable [MeasurableSpace A.Config] [MeasurableSingletonClass A.Config] [Countable A.Config]

theorem product_stationary (R : A.Label → PMF A.Label)
    (traffic : ∀ l, (∑' k, (A.traffic k : ℝ≥0∞) * R k l) = A.traffic l)
    (h : A.Config → ℝ≥0∞) (b : A.Config → A.Label → ℝ≥0∞) (H : V.Compatible h b)
    (chain : ∀ y k l, R k l ≠ 0 → b y k = b y l)
    [IsFiniteMeasure (eventLaw V.cell (populationWeight A h) true)]
    {f : State A.Config → ℝ≥0∞} (hf : Measurable f) (bound : ∀ z, f z ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ z, LeanQueueingTheory.Markov.ServiceFlight.future (dynamics V.cell (V.physical.dispatcher R).kernel)
      f (z,t) ∂timeLaw V.cell (populationWeight A h)) = ∫⁻ z, f z ∂timeLaw V.cell (populationWeight A h) :=
  V.physical.product_stationary R _ _ _ (V.factors h b H) traffic
    (fun y k l p => congrArg (· * (A.weight y : ℝ≥0∞)) (chain y k l p)) hf bound ht

end Speeds
end LeanQueueingTheory.Network.BCMP.ServiceOrder.Component
