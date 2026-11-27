import LeanQueueingTheory.NetworkCalculus.MinPlus
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! # Stochastic network calculus, textbook §8.3.3
The measure inequalities use outer probability and hence apply to measurable
tail events without any additional separability assumptions. Every bound is
uniform in the fixed horizon. No independence of flows or nodes is assumed.
-/
namespace LeanQueueingTheory.NetworkCalculus
open MeasureTheory Set
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]
abbrev Flow (Ω : Type*) := Ω → Curve

def Tail (P : Measure Ω) (X : Ω → ℝ≥0∞) (f : Curve) : Prop :=
  ∀ x : ℝ≥0, P {ω | (x : ℝ≥0∞) < X ω} ≤ f x

theorem tail_mono {P : Measure Ω} {X Y : Ω → ℝ≥0∞} {f : Curve} (h : Tail P Y f)
    (hle : X ≤ Y) : Tail P X f := fun x =>
  (measure_mono (fun ω hω => lt_of_lt_of_le hω (hle ω))).trans (h x)

theorem tail_add {P : Measure Ω} {X Y Z : Ω → ℝ≥0∞} {f g : Curve}
    (hx : Tail P X f) (hy : Tail P Y g) (h : ∀ ω, Z ω ≤ X ω+Y ω) : Tail P Z (conv f g) := by
  intro x
  apply le_conv
  rintro u v rfl
  have sub : {ω | ↑(u+v) < Z ω} ⊆ {ω | (u : ℝ≥0∞) < X ω} ∪ {ω | (v : ℝ≥0∞) < Y ω} := by
    intro ω hω
    by_contra! hn
    have hh : X ω ≤ u ∧ Y ω ≤ v := by simpa only [mem_union,mem_ofPred_eq,not_or,not_lt] using hn
    exact (not_lt_of_ge ((h ω).trans (add_le_add hh.1 hh.2))) hω
  exact (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add (hx u) (hy v)))

/-- Virtual backlog over all intervals ending at the fixed horizon. -/
noncomputable def virtual (A α : Curve) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ p : {p : ℝ≥0 × ℝ≥0 // p.1+p.2=t}, A t - (A p.val.1 + α p.val.2)

theorem virtual_le {A α : Curve} {t : ℝ≥0} {b : ℝ≥0∞} :
    virtual A α t ≤ b ↔ ∀ u v, u+v=t → A t ≤ b+(A u+α v) := by
  rw [virtual,iSup_le_iff]
  constructor
  · intro h u v he
    exact tsub_le_iff_right.mp (h ⟨(u,v),he⟩)
  · intro h p
    exact tsub_le_iff_right.mpr (h _ _ p.property)

noncomputable def serviceDebt (A D β : Curve) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ s : Set.Iic t, conv A β s - D s

theorem debt_le {A D β : Curve} {t : ℝ≥0} {b : ℝ≥0∞} :
    serviceDebt A D β t ≤ b ↔ ∀ s ≤ t, conv A β s ≤ b+D s := by
  rw [serviceDebt,iSup_le_iff]
  constructor
  · intro h s hs; exact tsub_le_iff_right.mp (h ⟨s,hs⟩)
  · intro h s; exact tsub_le_iff_right.mpr (h _ s.property)

def TAC (P : Measure Ω) (A : Flow Ω) (α f : Curve) : Prop :=
  ∀ u v, Tail P (fun ω => A ω (u+v) - (A ω u+α v)) f

def VBC (P : Measure Ω) (A : Flow Ω) (α f : Curve) : Prop :=
  ∀ t, Tail P (fun ω => virtual (A ω) α t) f

def WeakService (P : Measure Ω) (A D : Flow Ω) (β g : Curve) : Prop :=
  ∀ t, Tail P (fun ω => conv (A ω) β t - D ω t) g

def PathService (P : Measure Ω) (A D : Flow Ω) (β g : Curve) : Prop :=
  ∀ t, Tail P (fun ω => serviceDebt (A ω) (D ω) β t) g

def IntervalEnvelope (P : Measure Ω) (S : Flow Ω) (s ε : Curve) : Prop :=
  ∀ u v, Tail P (fun ω => s v - (S ω (u+v)-S ω u)) ε

noncomputable def envelopeDebt (S s : Curve) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ p : {p : ℝ≥0 × ℝ≥0 // p.1+p.2=t}, s p.val.2 - (S t-S p.val.1)

def PathEnvelope (P : Measure Ω) (S : Flow Ω) (s ε : Curve) : Prop :=
  ∀ t, Tail P (fun ω => envelopeDebt (S ω) s t) ε

theorem path_interval {P : Measure Ω} {S : Flow Ω} {s ε : Curve} (h : PathEnvelope P S s ε) :
    IntervalEnvelope P S s ε := by
  intro u v
  exact tail_mono (h (u+v)) fun ω => iSup_le_iff.mp (le_refl (envelopeDebt (S ω) s (u+v))) ⟨(u,v),rfl⟩

theorem vbc_tac {P : Measure Ω} {A : Flow Ω} {α f : Curve} (h : VBC P A α f) : TAC P A α f := by
  intro u v
  exact tail_mono (h (u+v)) fun ω =>
    tsub_le_iff_right.mpr ((virtual_le.mp le_rfl) u v rfl)

theorem path_weak {P : Measure Ω} {A D : Flow Ω} {β g : Curve} (h : PathService P A D β g) :
    WeakService P A D β g := fun t => tail_mono (h t) fun _ =>
      tsub_le_iff_right.mpr ((debt_le.mp le_rfl) t le_rfl)

theorem stochastic_backlog {P : Measure Ω} {A D : Flow Ω} {α β f g : Curve}
    (ha : VBC P A α f) (hs : WeakService P A D β g) (t : ℝ≥0) :
    Tail P (fun ω => (A ω t - D ω t) - vertical α β) (conv f g) := by
  apply tail_add (ha t) (hs t)
  intro ω
  let a := virtual (A ω) α t
  let b := conv (A ω) β t - D ω t
  have hc : A ω t ≤ (a+vertical α β) + conv (A ω) β t := by
    rw [add_comm]
    apply tsub_le_iff_right.mp
    apply le_conv
    intro u v he
    have h₁ := (virtual_le.mp (le_refl a)) u v he
    have h₂ : α v ≤ vertical α β + β v := tsub_le_iff_right.mp (le_iSup (fun x => α x-β x) v)
    apply tsub_le_iff_right.mpr
    exact h₁.trans ((add_le_add (le_refl a) (add_le_add (le_refl _) h₂)).trans (le_of_eq (by ac_rfl)))
  have hd : conv (A ω) β t ≤ b + D ω t := tsub_le_iff_right.mp le_rfl
  apply tsub_le_iff_right.mpr
  apply tsub_le_iff_right.mpr
  exact hc.trans ((add_le_add (le_refl _) hd).trans (le_of_eq (by dsimp only [a,b]; ac_rfl)))

theorem stochastic_output {P : Measure Ω} {A D : Flow Ω} {α β f g : Curve}
    (hc : ∀ ω, D ω ≤ A ω) (ha : VBC P A α f) (hs : PathService P A D β g) :
    VBC P D (deconv α β) (conv f g) := by
  intro t
  apply tail_add (ha t) (hs t)
  intro ω
  let a := virtual (A ω) α t
  let b := serviceDebt (A ω) (D ω) β t
  apply virtual_le.mpr
  rintro u v rfl
  have H : D ω (u+v) ≤ conv (A ω) β u + (a + deconv α β v) := by
    apply tsub_le_iff_right.mp
    apply le_conv
    rintro j k rfl
    have h₁ := (virtual_le.mp (le_refl a)) j (k+v) (add_assoc j k v).symm
    have h₂ : α (k+v) ≤ deconv α β v + β k := by
      rw [add_comm k v]; exact tsub_le_iff_right.mp (le_deconv α β v k)
    apply tsub_le_iff_right.mpr
    exact (hc ω _).trans (h₁.trans ((add_le_add (le_refl a) (add_le_add (le_refl _) h₂)).trans
      (le_of_eq (by ac_rfl))))
  have hd := (debt_le.mp (le_refl b)) u (le_self_add : u ≤ u+v)
  exact H.trans ((add_le_add hd (le_refl _)).trans (le_of_eq (by dsimp only [a,b]; ac_rfl)))

theorem stochastic_tandem {P : Measure Ω} {A D E : Flow Ω} {β γ f g : Curve}
    (h : PathService P A D β f) (h' : PathService P D E γ g) :
    PathService P A E (conv β γ) (conv f g) := by
  intro t
  apply tail_add (h t) (h' t)
  intro ω
  let a := serviceDebt (A ω) (D ω) β t
  let b := serviceDebt (D ω) (E ω) γ t
  apply debt_le.mpr
  intro s hs
  rw [←conv_assoc]
  have H : conv (conv (A ω) β) γ s ≤ conv (D ω) γ s + a := by
    apply tsub_le_iff_right.mp
    apply le_conv
    rintro u v rfl
    have hh := (debt_le.mp (le_refl a)) u (le_trans le_self_add hs)
    apply tsub_le_iff_right.mpr
    exact (conv_le ..).trans ((add_le_add hh (le_refl _)).trans (le_of_eq (by ac_rfl)))
  have hh := (debt_le.mp (le_refl b)) s hs
  exact H.trans ((add_le_add hh (le_refl a)).trans (le_of_eq (by dsimp only [a,b]; ac_rfl)))

theorem stochastic_aggregate {P : Measure Ω} {A B : Flow Ω} {α β f g : Curve}
    (h : VBC P A α f) (h' : VBC P B β g) :
    VBC P (fun ω t => A ω t+B ω t) (fun t => α t+β t) (conv f g) := by
  intro t
  apply tail_add (h t) (h' t)
  intro ω
  apply virtual_le.mpr
  intro u v he
  have h₁ := (virtual_le.mp (le_refl (virtual (A ω) α t))) u v he
  have h₂ := (virtual_le.mp (le_refl (virtual (B ω) β t))) u v he
  exact (add_le_add h₁ h₂).trans (le_of_eq (by dsimp only; ac_rfl))

theorem tac_aggregate {P : Measure Ω} {A B : Flow Ω} {α β f g : Curve}
    (h : TAC P A α f) (h' : TAC P B β g) :
    TAC P (fun ω t => A ω t+B ω t) (fun t => α t+β t) (conv f g) := by
  intro u v
  apply tail_add (h u v) (h' u v)
  intro ω
  apply tsub_le_iff_right.mpr
  have H (X : Curve) (c : Curve) : X (u+v) ≤ X (u+v) - (X u+c v) + (X u+c v) :=
    tsub_le_iff_right.mp le_rfl
  exact (add_le_add (H (A ω) α) (H (B ω) β)).trans (le_of_eq (by dsimp only; ac_rfl))

end LeanQueueingTheory.NetworkCalculus
