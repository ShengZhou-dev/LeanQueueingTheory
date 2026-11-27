import LeanQueueingTheory.Network.MulticlassFlows

/-! # The BCMP population factor for open and closed routing chains -/
namespace LeanQueueingTheory.Network.PopulationGate
open Function
open scoped ENNReal NNReal
variable {E G : Type*} [Fintype G] [DecidableEq G]

/-- Each routing chain has a multiplier at each possible population.
The restriction to closed populations is applied separately. -/
noncomputable def populationWeight (gate : G → ℕ → ℝ≥0∞) (n : G → ℕ) :=
  ∏ c,∏ k ∈ Finset.range (n c),gate c k

theorem step (gate : G → ℕ → ℝ≥0∞) (n : G → ℕ) (c : G) :
    populationWeight gate (addCustomer n c)=populationWeight gate n*gate c (n c) := by
  let f (l : G) := ∏ k ∈ Finset.range (n l),gate l k
  have changeAt : (fun l => ∏ k ∈ Finset.range (addCustomer n c l),gate l k)=update f c (f c*gate c (n c)) := by
    funext l; by_cases h : l=c <;> simp [h,addCustomer,Finset.prod_range_succ,f]
  rw [populationWeight,changeAt,Finset.prod_update_of_mem (Finset.mem_univ c),Finset.sdiff_singleton_eq_erase]
  change _=(∏ l,f l)*gate c (n c)
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ c)]; ac_rfl

variable (J : Mechanisms E G) (n : E → G → ℕ) (fixed : (G → ℕ) → Prop)

/-- The feasible set may fix the populations of closed chains. An external
arrival or exit on an open chain preserves membership in this set. -/
structure PopulationChanges : Prop where
  enter : ∀ c x y,J.input c x y≠0 → n y=addCustomer (n x) c ∧ (fixed (n x) ↔ fixed (n y))
  leave : ∀ c x y,J.exit c x y≠0 → n x=addCustomer (n y) c ∧ (fixed (n x) ↔ fixed (n y))
  same : ∀ x y,J.within x y≠0 → n x=n y

open Classical in
noncomputable def potential (gate : G → ℕ → ℝ≥0∞) (x : E) :=
  if fixed (n x) then populationWeight gate (n x) else 0

theorem compatible (N : PopulationChanges J n fixed) (gate : G → ℕ → ℝ≥0∞) :
    Compatible J (potential n fixed gate) (fun c x => gate c (n x c)) := by
  classical
  constructor
  · intro c x y h
    obtain ⟨hy,eq⟩ := N.enter c x y h
    by_cases yes : fixed (n x)
    · simp only [potential,if_pos yes,if_pos (eq.mp yes)]
      rw [hy,step]
    · simp [potential,yes,mt eq.mpr yes]
  · intro c x y h
    obtain ⟨hx,eq⟩ := N.leave c x y h
    by_cases yes : fixed (n y)
    · simp only [potential,if_pos yes,if_pos (eq.mpr yes)]
      rw [hx,step]
    · simp [potential,yes,mt eq.mp yes]
  · intro x y h; simp only [potential,N.same x y h]

end LeanQueueingTheory.Network.PopulationGate
