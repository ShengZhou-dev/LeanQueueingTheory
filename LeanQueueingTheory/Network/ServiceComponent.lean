import LeanQueueingTheory.Network.PortDispatcher

/-! # Finite compositions of service centers and external arrival clocks -/
namespace LeanQueueingTheory.Network.BCMP.ServiceOrder
open MeasureTheory ServiceBox
open scoped ENNReal NNReal

namespace Ports
variable {S T K L : Type} (P : Ports S K) (Q : Ports T L)

def pairRank (x : S × T) : K ⊕ L → Type
  | .inl k => P.Rank x.1 k
  | .inr l => Q.Rank x.2 l

private def splitGap : (Σ x, Σ k, pairRank P Q x k) ≃ (P.Gap × T) ⊕ (S × Q.Gap) where
  toFun
    | ⟨(y,z),.inl k,r⟩ => .inl (⟨y,k,r⟩,z)
    | ⟨(y,z),.inr l,r⟩ => .inr (y,⟨z,l,r⟩)
  invFun
    | .inl (⟨y,k,r⟩,z) => ⟨(y,z),.inl k,r⟩
    | .inr (y,⟨z,l,r⟩) => ⟨(y,z),.inr l,r⟩
  left_inv := by rintro ⟨⟨y,z⟩,k,r⟩; cases k <;> rfl
  right_inv := by rintro (⟨⟨y,k,r⟩,z⟩|⟨y,⟨z,k,r⟩⟩) <;> rfl

private def splitFace : (Σ x : S × T, P.Live x.1 ⊕ Q.Live x.2) ≃ (P.Face × T) ⊕ (S × Q.Face) where
  toFun
    | ⟨(y,z),.inl a⟩ => .inl (⟨y,a⟩,z)
    | ⟨(y,z),.inr b⟩ => .inr (y,⟨z,b⟩)
  invFun
    | .inl (⟨y,a⟩,z) => ⟨(y,z),.inl a⟩
    | .inr (y,⟨z,b⟩) => ⟨(y,z),.inr b⟩
  left_inv := by rintro ⟨⟨y,z⟩,(a|b)⟩ <;> rfl
  right_inv := by rintro (⟨⟨y,a⟩,z⟩|⟨y,⟨z,b⟩⟩) <;> rfl

def pair : Ports (S × T) (K ⊕ L) where
  Live x := P.Live x.1 ⊕ Q.Live x.2
  Rank := P.pairRank Q
  draw x
    | .inl k => P.draw x.1 k
    | .inr l => Q.draw x.2 l
  fill s := (splitGap P Q).trans ((Equiv.sumCongr ((P.fill s).prodCongr (.refl T))
    ((Equiv.refl S).prodCongr (Q.fill s))).trans (splitFace P Q).symm)

end Ports

open Classical in
/-- Coordinates in Keep represent jobs persisting through the intermediate
configuration. Reservoir clocks are exponential and can restart after a jump. -/
structure Component where
  Config : Type
  Label : Type
  ports : Ports Config Label
  Slot : Config → Type
  finiteSlot : ∀ x, Fintype (Slot x)
  Keep : Config → Type
  retain : ∀ x, Keep x ↪ Slot x
  work : ∀ x, Slot x → WorkLaw
  rate : ∀ x, Slot x → ℝ≥0
  tag : ∀ x, ports.Live x ↪ Slot x
  idle : ∀ x j, j ∉ Set.range (tag x) → rate x j = 0
  weight : Config → ℝ≥0
  traffic : Label → ℝ≥0
  adjacent : ∀ s (u : ports.Gap),
    let e := ports.fill s u
    (weight e.1 : ℝ≥0∞) * rate e.1 (tag e.1 e.2) =
      (weight u.1 : ℝ≥0∞) * traffic u.2.1 * ports.draw u.1 u.2.1 u.2.2
  ephemeral : ∀ x j, j ∉ Set.range (retain x) → (work x j).residual = (work x j).law
  survivors : ∀ s (u : ports.Gap), Keep u.1 ↪ Slot (ports.fill s u).1
  survivor_law : ∀ s (u : ports.Gap) i,
    let e := ports.fill s u
    let j := survivors s u i
    (if tag e.1 e.2 = j then if s = .admission then (work e.1 j).law else Measure.dirac 0
      else (work e.1 j).residual) = (work u.1 (retain u.1 i)).residual
  new_law : ∀ (u : ports.Gap) t, t ∉ Set.range (survivors .admission u) →
    let e := ports.fill .admission u
    (if tag e.1 e.2 = t then (work e.1 t).law else (work e.1 t).residual) = (work e.1 t).law

namespace Component
open Classical
attribute [instance] finiteSlot
variable (A B : Component)

private def pairSurvivors (s : Side) (u : (A.ports.pair B.ports).Gap) :
    (A.Keep u.1.1 ⊕ B.Keep u.1.2) ↪
      (A.Slot ((A.ports.pair B.ports).fill s u).1.1 ⊕ B.Slot ((A.ports.pair B.ports).fill s u).1.2) :=
  match u with
  | ⟨(y,z),.inl k,r⟩ => (A.survivors s ⟨y,k,r⟩).sumMap (B.retain z)
  | ⟨(y,z),.inr l,r⟩ => (A.retain y).sumMap (B.survivors s ⟨z,l,r⟩)

private theorem times_right {a b v t m : ℝ≥0} {p : ℝ≥0∞}
    (h : (a : ℝ≥0∞)*v = (b : ℝ≥0∞)*t*p) :
    ((a*m : ℝ≥0) : ℝ≥0∞)*v = ((b*m : ℝ≥0) : ℝ≥0∞)*t*p := by
  push_cast
  rw [mul_right_comm (a : ℝ≥0∞),h]
  ac_rfl

private theorem times_left {a b v t m : ℝ≥0} {p : ℝ≥0∞}
    (h : (a : ℝ≥0∞)*v = (b : ℝ≥0∞)*t*p) :
    ((m*a : ℝ≥0) : ℝ≥0∞)*v = ((m*b : ℝ≥0) : ℝ≥0∞)*t*p := by
  rw [mul_comm m a,mul_comm m b]
  exact times_right h

private theorem sameIf {p q : Prop} {α : Type*} (dp : Decidable p) (dq : Decidable q) (a b : α)
    (eq : p ↔ q) : @ite α p dp a b = @ite α q dq a b := by
  by_cases h : p
  · rw [if_pos h,if_pos (eq.mp h)]
  · rw [if_neg h,if_neg (fun hq => h (eq.mpr hq))]

/-- Composition leaves the clocks of every untouched job attached to the same
job. Its state weight is the product, including when ports subsequently route
customers between the two components. -/
noncomputable def pair : Component where
  Config := A.Config × B.Config
  Label := A.Label ⊕ B.Label
  ports := A.ports.pair B.ports
  Slot x := A.Slot x.1 ⊕ B.Slot x.2
  finiteSlot _ := inferInstance
  Keep x := A.Keep x.1 ⊕ B.Keep x.2
  retain x := (A.retain x.1).sumMap (B.retain x.2)
  work x := Sum.elim (A.work x.1) (B.work x.2)
  rate x := Sum.elim (A.rate x.1) (B.rate x.2)
  tag x := (A.tag x.1).sumMap (B.tag x.2)
  idle := by
    rintro ⟨y,z⟩ (a|b) h
    · exact A.idle y a (fun ⟨i,e⟩ => h ⟨.inl i,congrArg Sum.inl e⟩)
    · exact B.idle z b (fun ⟨i,e⟩ => h ⟨.inr i,congrArg Sum.inr e⟩)
  weight x := A.weight x.1 * B.weight x.2
  traffic := Sum.elim A.traffic B.traffic
  adjacent := by
    rintro s ⟨⟨y,z⟩,(k|l),r⟩
    · let u : A.ports.Gap := ⟨y,k,r⟩
      let e := A.ports.fill s u
      change ((A.weight e.1 * B.weight z : ℝ≥0) : ℝ≥0∞) * A.rate e.1 (A.tag e.1 e.2) =
        ((A.weight y * B.weight z : ℝ≥0) : ℝ≥0∞) * A.traffic k * A.ports.draw y k r
      exact times_right (A.adjacent s u)
    · let u : B.ports.Gap := ⟨z,l,r⟩
      let e := B.ports.fill s u
      change ((A.weight y * B.weight e.1 : ℝ≥0) : ℝ≥0∞) * B.rate e.1 (B.tag e.1 e.2) =
        ((A.weight y * B.weight z : ℝ≥0) : ℝ≥0∞) * B.traffic l * B.ports.draw z l r
      exact times_left (B.adjacent s u)
  ephemeral := by
    rintro ⟨y,z⟩ (a|b) h
    · exact A.ephemeral y a (fun ⟨i,e⟩ => h ⟨.inl i,congrArg Sum.inl e⟩)
    · exact B.ephemeral z b (fun ⟨i,e⟩ => h ⟨.inr i,congrArg Sum.inr e⟩)
  survivors := A.pairSurvivors B
  survivor_law := by
    rintro s ⟨⟨y,z⟩,(k|l),r⟩ (a|b)
    · refine Eq.trans ?_ (A.survivor_law s ⟨y,k,r⟩ a)
      exact sameIf _ _ _ _ (Iff.of_eq (Sum.inl.injEq ..))
    · exact if_neg Sum.inl_ne_inr
    · exact if_neg Sum.inr_ne_inl
    · refine Eq.trans ?_ (B.survivor_law s ⟨z,l,r⟩ b)
      exact sameIf _ _ _ _ (Iff.of_eq (Sum.inr.injEq ..))
  new_law := by
    rintro ⟨⟨y,z⟩,(k|l),r⟩ (a|b) h
    · have localLaw := A.new_law ⟨y,k,r⟩ a (fun ⟨i,e⟩ => h ⟨.inl i,congrArg Sum.inl e⟩)
      refine Eq.trans ?_ (localLaw)
      exact sameIf _ _ _ _ (Iff.of_eq (Sum.inl.injEq ..))
    · exact (if_neg Sum.inl_ne_inr).trans
        (B.ephemeral z b (fun ⟨i,e⟩ => h ⟨.inr i,congrArg Sum.inr e⟩))
    · exact (if_neg Sum.inr_ne_inl).trans
        (A.ephemeral y a (fun ⟨i,e⟩ => h ⟨.inl i,congrArg Sum.inl e⟩))
    · have localLaw := B.new_law ⟨z,l,r⟩ b (fun ⟨i,e⟩ => h ⟨.inr i,congrArg Sum.inr e⟩)
      refine Eq.trans ?_ (localLaw)
      exact sameIf _ _ _ _ (Iff.of_eq (Sum.inr.injEq ..))

end Component

end LeanQueueingTheory.Network.BCMP.ServiceOrder
