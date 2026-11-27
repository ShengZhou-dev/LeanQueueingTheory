import LeanQueueingTheory.Network.MulticlassFlows

/-! # Local equations for the service centers in a multiclass product-form network -/
namespace LeanQueueingTheory.Network.BCMP
open NodeTransfer RoutedNodes
open scoped ENNReal NNReal

structure Station (C E : Type*) where
  enter : C → Rates E
  leave : C → Rates E
  phase : Rates E

structure Balanced {C E : Type*} [Fintype C] (S : Station C E) (v : C → ℝ≥0) (w : E → ℝ≥0∞) : Prop where
  entry : ∀ c x,total (S.enter c) x=1
  exit : ∀ c y,push w (S.leave c) y=(v c:ℝ≥0∞)*w y
  service : ∀ y,push w S.phase y+∑ c,(v c:ℝ≥0∞)*push w (S.enter c) y=
    w y*(total S.phase y+∑ c,total (S.leave c) y)

variable {I C : Type*} {E : I → Type*} (s : (i : I) → Station C (E i))

def network : RoutedNodes.Nodes I C E where
  arrival k := (s k.1).enter k.2
  departure k := (s k.1).leave k.2
  remainder i := (s i).phase
  capacity _ := 0

theorem service_balance [Fintype C] (v : I × C → ℝ≥0) (w : (i : I) → E i → ℝ≥0∞)
    (localLaw : ∀ i,Balanced (s i) (fun c => v (i,c)) (w i)) : ServiceBalance (network s) v w :=
  ⟨fun k => (localLaw k.1).entry k.2,fun k => (localLaw k.1).exit k.2,fun i => (localLaw i).service⟩

end LeanQueueingTheory.Network.BCMP
