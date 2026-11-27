import LeanQueueingTheory.Network.ServiceComponent

/-! # Concrete service and reservoir components -/
namespace LeanQueueingTheory.Network.BCMP.ServiceOrder
open MeasureTheory ServiceBox
open scoped ENNReal NNReal
namespace Center
variable {C : Type} (A : Center C)
private instance (p : Policy) (n : ℕ) : Nonempty (Rank p n) := ⟨⟨0,ranks_pos p n⟩⟩

noncomputable def ports : Ports (Word C) C where
  Live x := Live A.policy x.1
  Rank y _ := Rank A.policy y.1
  draw y _ := PMF.uniformOfFintype (Rank A.policy y.1)
  fill s := (Equiv.sigmaCongrRight (fun y : Word C => Equiv.sigmaEquivProd C (Rank A.policy y.1))).trans (A.fill s)

noncomputable def clockRate (x : Word C) : Fin x.1 → ℝ≥0 :=
  Function.extend (tag A.policy x.1) (A.liveRate x) (fun _ => 0)

theorem clockRate_tag (x : Word C) (a : Live A.policy x.1) :
    A.clockRate x (tag A.policy x.1 a) = A.liveRate x a :=
  (tag_injective A.policy _).extend_apply _ _ _

variable (W : C → WorkLaw) (fifo : A.policy = .fifo → ∀ c, W c = WorkLaw.exponential)

include fifo in
private theorem survivor_work (s : Side) (y : Word C) (c : C) (r : Rank A.policy y.1) (i : Fin y.1) :
    let j := index s A.policy r
    let x := A.insert s y c r
    (@ite _ (spot A.policy r = j.succAbove i) (Classical.propDecidable _)
      (if s = .admission then (W (x.2 (j.succAbove i))).law else Measure.dirac 0) (W (x.2 (j.succAbove i))).residual) = (W (y.2 i)).residual := by
  simp only [insert,Fin.insertNth_apply_succAbove]
  by_cases h : s = .admission ∧ A.policy = .fifo
  · rw [if_pos h.1,fifo h.2,WorkLaw.exponential_residual,ite_self]
  · rw [index,if_neg h,if_neg (Fin.ne_succAbove _ _)]

include fifo in
private theorem new_work (y : Word C) (c : C) (r : Rank A.policy y.1) (t : Fin (y.1+1))
    (absent : t ∉ Set.range (index .admission A.policy r).succAbove) :
    let x := A.insert .admission y c r
    (@ite _ (spot A.policy r = t) (Classical.propDecidable _) (W (x.2 t)).law (W (x.2 t)).residual) = (W (x.2 t)).law := by
  have eq : t = index .admission A.policy r := by simpa using absent
  subst t
  by_cases h : A.policy = .fifo
  · simp only [fifo h,WorkLaw.exponential_residual,ite_self]
  · simp [index,h]

noncomputable def component (θ : C → ℝ≥0) : Component where
  Config := Word C
  Label := C
  ports := A.ports
  Slot x := Fin x.1
  finiteSlot _ := inferInstance
  Keep x := Fin x.1
  retain _ := Function.Embedding.refl _
  work x j := W (x.2 j)
  rate := A.clockRate
  tag x := ⟨tag A.policy x.1,tag_injective _ _⟩
  idle x j h := Function.extend_apply' _ _ j h
  weight := A.weight θ
  traffic := θ
  adjacent := by
    rintro s ⟨y,c,r⟩
    change Rank A.policy y.1 at r
    let x := A.insert s y c r
    change (A.weight θ x : ℝ≥0∞) * A.clockRate x (tag A.policy x.1 r) =
      (A.weight θ y : ℝ≥0∞) * θ c * PMF.uniformOfFintype (Rank A.policy y.1) r
    rw [A.clockRate_tag x r,PMF.uniformOfFintype_apply (α := Rank A.policy y.1) r]
    have eq := congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) (A.adjacent θ s y c r)
    have hn : (ranks A.policy y.1 : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (ranks_pos _ _).ne'
    simp only [ENNReal.coe_mul,ENNReal.coe_inv hn,ENNReal.coe_natCast,div_eq_mul_inv] at eq
    change (A.weight θ (A.insert s y c r) : ℝ≥0∞) * A.rate (A.insert s y c r).2 r = _
    rw [show Fintype.card (Rank A.policy y.1) = ranks A.policy y.1 from Fintype.card_fin _]
    exact eq
  ephemeral _ j h := False.elim (h ⟨j,rfl⟩)
  survivors s u := (index s A.policy u.2.2).succAboveEmb
  survivor_law s u i := A.survivor_work W fifo s u.1 u.2.1 u.2.2 i
  new_law u t h := A.new_work W fifo u.1 u.2.1 u.2.2 t h

end Center

namespace Component

private noncomputable def reservoirPorts : Ports Unit Unit where
  Live _ := Unit
  Rank _ _ := Unit
  draw _ _ := PMF.pure ()
  fill _ := ⟨fun _ => ⟨(),()⟩,fun _ => ⟨(),(),()⟩,by rintro ⟨⟨⟩,⟨⟩,⟨⟩⟩; rfl,by rintro ⟨⟨⟩,⟨⟩⟩; rfl⟩

/-- An external Poisson arrival clock. Its state-dependent speed multiplier
is supplied at assembly. A unit-rate self-routing copy also covers idle states. -/
noncomputable def reservoir (intensity : ℝ≥0) : Component where
  Config := Unit
  Label := Unit
  ports := reservoirPorts
  Slot _ := Unit
  finiteSlot _ := inferInstance
  Keep _ := Empty
  retain _ := ⟨Empty.elim,fun a => a.elim⟩
  work _ _ := WorkLaw.exponential
  rate _ _ := intensity
  tag _ := Function.Embedding.refl _
  idle _ j h := False.elim (h ⟨j,rfl⟩)
  weight _ := 1
  traffic _ := intensity
  adjacent := by
    rintro s ⟨⟨⟩,⟨⟩,⟨⟩⟩
    change (1 : ℝ≥0∞)*intensity = 1*intensity*PMF.pure () ()
    simp
  ephemeral _ _ _ := WorkLaw.exponential_residual
  survivors _ _ := ⟨Empty.elim,fun a => a.elim⟩
  survivor_law _ _ i := i.elim
  new_law _ _ _ := by simp

end Component
end LeanQueueingTheory.Network.BCMP.ServiceOrder
