import LeanQueueingTheory.Network.ProductBalance
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Lifting local event rates to a product of countable node states

These matrices carry unnormalized event mass. Their product sums over the state
after removal and before admission, including when both events occur at one node.
-/
namespace LeanQueueingTheory.Network.NodeTransfer
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

abbrev Rates (E : Type*) := E → E → ℝ≥0∞

noncomputable def push {E : Type*} (w : E → ℝ≥0∞) (K : Rates E) (y : E) :=
  ∑' x, w x * K x y

noncomputable def total {E : Type*} (K : Rates E) (x : E) := ∑' y, K x y

noncomputable def thenRate {E : Type*} (K L : Rates E) (x y : E) :=
  ∑' z, K x z * L z y

theorem push_then {E : Type*} (w : E → ℝ≥0∞) (K L : Rates E) :
    push w (thenRate K L) = push (push w K) L := by
  funext y
  simp only [push,thenRate,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right,mul_assoc]
  exact ENNReal.tsum_comm

theorem total_then {E : Type*} (K L : Rates E) (hL : ∀ x,total L x=1) (x : E) :
    total (thenRate K L) x=total K x := by
  unfold total thenRate
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left,show ∀ z,∑' y,L z y=1 from hL,mul_one]

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*}

noncomputable def product (w : (i : I) → E i → ℝ≥0∞) (x : ∀ i,E i) := ∏ i,w i (x i)

noncomputable def others (w : (i : I) → E i → ℝ≥0∞) (i : I) (x : ∀ j,E j) :=
  ∏ j ∈ Finset.univ.erase i,w j (x j)

theorem split (w : (i : I) → E i → ℝ≥0∞) (i : I) (x : ∀ j,E j) :
    product w x=others w i x * w i (x i) := by
  rw [product,others,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

omit [Fintype I] in
private theorem inject_update (x : ∀ j,E j) (i : I) : Injective (update x i) := by
  intro a b h
  simpa using congrFun h i

open Classical in
noncomputable def lift (i : I) (K : Rates (E i)) (x y : ∀ j,E j) :=
  if x=update y i (x i) then K (x i) (y i) else 0

omit [Fintype I] in
private theorem same_iff (i : I) (x y : ∀ j,E j) :
    x=update y i (x i) ↔ y=update x i (y i) := by
  have h (u v : ∀ j,E j) (eq : u=update v i (u i)) : v=update u i (v i) := by
    funext j; by_cases hj : j=i
    · subst j; simp
    · simpa [update_of_ne hj] using (congrFun eq j).symm
  exact ⟨h x y,h y x⟩

theorem push_lift (w : (i : I) → E i → ℝ≥0∞) (i : I) (K : Rates (E i)) (y : ∀ j,E j) :
    push (product w) (lift i K) y=others w i y * push (w i) K (y i) := by
  classical
  let f := fun x => product w x * lift i K x y
  have support : support f ⊆ Set.range (update y i) := by
    intro x hx
    by_contra h
    have hn : x ≠ update y i (x i) := fun e => h ⟨x i,e.symm⟩
    exact hx (by simp [f,lift,hn])
  change ∑' x,f x=_
  rw [← (inject_update y i).tsum_eq support, push,← ENNReal.tsum_mul_left]
  apply tsum_congr; intro a
  have he : others w i (update y i a)=others w i y := by
    apply Finset.prod_congr rfl; intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  simp [f,lift,split w i (update y i a),he,mul_assoc]

theorem total_lift (i : I) (K : Rates (E i)) (x : ∀ j,E j) :
    total (lift i K) x=total K (x i) := by
  classical
  let f := lift i K x
  have hs : support f ⊆ Set.range (update x i) := by
    intro y hy; by_contra h
    have ne : x ≠ update y i (x i) := fun e => h ⟨y i,((same_iff i x y).mp e).symm⟩
    exact hy (by simp [f,lift,ne])
  change ∑' y,f y=_
  rw [← (inject_update x i).tsum_eq hs]
  apply tsum_congr; intro a
  have e : x=update (update x i a) i (x i) := by simp
  change (if x=update (update x i a) i (x i) then K (x i) (update x i a i) else 0)=K (x i) a
  rw [if_pos e,update_self]

variable [∀ i,MeasurableSpace (E i)] (π : (i : I) → Measure (E i)) [∀ i,IsProbabilityMeasure (π i)]

omit [DecidableEq I] in
theorem product_mass (x : ∀ i,E i) :
    Measure.pi π {x}=product (fun i z => π i {z}) x := Measure.pi_singleton ..

omit [DecidableEq I] in
theorem independent : iIndepFun (fun i (x : ∀ j,E j) => x i) (Measure.pi π) :=
  iIndepFun_pi (fun _ => measurable_id.aemeasurable)

end LeanQueueingTheory.Network.NodeTransfer
