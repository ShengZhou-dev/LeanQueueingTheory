import LeanQueueingTheory.Network.ServiceAssembly
import LeanQueueingTheory.Network.BCMPPopulation

/-! # State-dependent external rates and fixed populations of closed chains -/
namespace LeanQueueingTheory.Network.BCMP.ServiceOrder
open ServiceBox MeasureTheory ResidualNetwork
open scoped ENNReal NNReal

namespace Center
variable {C : Type}
def firstCome (capacity : ℕ → ℝ≥0) (pos : ∀ n, 0 < capacity n) : Center C :=
  ⟨.fifo,capacity,pos,fun _ => 1,fun _ => one_pos,fun _ _ => rfl⟩

def preemptiveStack (m : C → ℝ≥0) (hm : ∀ c, 0 < m c) : Center C :=
  ⟨.stack,fun _ => 1,fun _ => one_pos,m,hm,by simp⟩

def processorSharing (m : C → ℝ≥0) (hm : ∀ c, 0 < m c) : Center C :=
  ⟨.sharing,fun _ => 1,fun _ => one_pos,m,hm,by simp⟩

noncomputable def infiniteServer (m : C → ℝ≥0) (hm : ∀ c, 0 < m c) : Center C :=
  ⟨.infinite,fun n => n+1,fun _ => by positivity,m,hm,by simp⟩
end Center

namespace Component
variable {G : Type} [DecidableEq G]
private def addOne (n : G → ℕ) (g : G) := fun j => n j + if j = g then 1 else 0

/-- Every port has a chain, and each reservoir measures the population
of its own chain. Real service clocks run at their discipline's base rate. -/
structure Census (A : Component) (G : Type) [DecidableEq G] where
  group : A.Label → G
  external : A.Label → Bool
  population : A.Config → G → ℕ
  meter : ∀ x, A.Slot x → Option G
  count_fill : ∀ s (u : A.ports.Gap), population (A.ports.fill s u).1 =
    if external u.2.1 then population u.1 else addOne (population u.1) (group u.2.1)
  meter_fill : ∀ s (u : A.ports.Gap), let e := A.ports.fill s u
    meter e.1 (A.tag e.1 e.2) = if external u.2.1 then some (group u.2.1) else none

namespace Census
variable {A B : Component}

def customers {C : Type} (g : C → G) (x : Word C) (j : G) := ∑ i, if j = g (x.2 i) then 1 else 0

noncomputable def center {C : Type} (A : Center C) (W : C → WorkLaw)
    (hf : A.policy = .fifo → ∀ c, W c = WorkLaw.exponential) (θ : C → ℝ≥0) (g : C → G) :
    Census (A.component W hf θ) G where
  group := g
  external _ := false
  population := customers g
  meter _ _ := none
  count_fill := by
    rintro s ⟨x,c,r⟩
    change Word C at x
    change C at c
    change Rank A.policy x.1 at r
    funext j
    let k := index s A.policy r
    let u : Fin (x.1+1) → C := k.insertNth c x.2
    let f := fun i => if j = g (u i) then 1 else 0
    change (∑ i, f i) = customers g x j + if j = g c then 1 else 0
    rw [Fin.sum_univ_succAbove f k]
    simp only [f,u,customers,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact Nat.add_comm ..
  meter_fill _ _ := rfl

def reservoir (g : G) (intensity : ℝ≥0) : Census (Component.reservoir intensity) G where
  group _ := g
  external _ := true
  population _ _ := 0
  meter _ _ := some g
  count_fill _ _ := rfl
  meter_fill _ _ := rfl

def pair (a : Census A G) (b : Census B G) : Census (A.pair B) G where
  group := Sum.elim a.group b.group
  external := Sum.elim a.external b.external
  population x := a.population x.1 + b.population x.2
  meter x := Sum.elim (a.meter x.1) (b.meter x.2)
  count_fill := by
    rintro s ⟨⟨y,z⟩,(k|l),r⟩
    · let u : A.ports.Gap := ⟨y,k,r⟩
      change a.population (A.ports.fill s u).1 + b.population z = if a.external k then _ else _
      rw [a.count_fill]
      cases a.external k
      · funext j
        exact Nat.add_right_comm _ _ _
      · rfl
    · let u : B.ports.Gap := ⟨z,l,r⟩
      change a.population y + b.population (B.ports.fill s u).1 = if b.external l then _ else _
      rw [b.count_fill]
      cases b.external l
      · funext j
        exact (Nat.add_assoc ..).symm
      · rfl
  meter_fill := by
    rintro s ⟨⟨y,z⟩,(k|l),r⟩
    · exact a.meter_fill s ⟨y,k,r⟩
    · exact b.meter_fill s ⟨z,l,r⟩

variable (N : Census A G) (gate : G → ℕ → ℝ≥0)
def multiplier (x : A.Config) (j : A.Slot x) : ℝ≥0 :=
  (N.meter x j).elim 1 (fun g => gate g (N.population x g))

noncomputable def speeds (active : ∀ x, ∃ j, 0 < A.rate x j * N.multiplier gate x j) : Speeds A :=
  ⟨N.multiplier gate,active⟩

private theorem addOne_eq (n : G → ℕ) (g : G) : addOne n g = addCustomer n g := by
  ext j
  by_cases h : j=g <;> simp [addOne,addCustomer,h]

variable [Fintype G] (fixed : (G → ℕ) → Prop)
open Classical in
noncomputable def potential (n : G → ℕ) : ℝ≥0∞ :=
  if fixed n then PopulationGate.populationWeight (fun g k => gate g k) n else 0

theorem compatible (active : ∀ x, ∃ j, 0 < A.rate x j * N.multiplier gate x j)
    (openGroup : ∀ k, N.external k = true → ∀ n, fixed n ↔ fixed (addCustomer n (N.group k))) :
    (N.speeds gate active).Compatible (fun x => potential gate fixed (N.population x))
      (fun y k => potential gate fixed (addCustomer (N.population y) (N.group k))) := by
  intro s u
  let e := A.ports.fill s u
  change potential gate fixed (N.population e.1) *
    ((N.meter e.1 (A.tag e.1 e.2)).elim 1 (fun g => gate g (N.population e.1 g)) : ℝ≥0) = _
  rw [N.meter_fill s u,N.count_fill s u]
  cases h : N.external u.2.1 with
  | false => simp [addOne_eq]
  | true =>
    simp only [if_true,Option.elim_some]
    have eq := openGroup _ h (N.population u.1)
    by_cases yes : fixed (N.population u.1)
    · simp only [potential,if_pos yes,if_pos (eq.mp yes),PopulationGate.step]
    · simp [potential,yes,mt eq.mpr yes]

end Census
end Component
end LeanQueueingTheory.Network.BCMP.ServiceOrder
