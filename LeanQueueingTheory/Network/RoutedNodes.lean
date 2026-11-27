import LeanQueueingTheory.Network.NodeTransfer

/-! # Connecting multiclass quasi-reversible nodes

A port consists of a station and a class. An arrival and a removal may both
randomize the local state. Internal moves, unsuccessful proposals and service
phase changes belong to the remainder matrix of the corresponding station.
-/
namespace LeanQueueingTheory.Network.RoutedNodes
open MeasureTheory ProbabilityTheory NodeTransfer
open scoped ENNReal NNReal
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] {E : I → Type*}

abbrev Port (I C : Type*) := I × C
abbrev Label (I C : Type*) := I ⊕ ((I × C) ⊕ ((I × C) ⊕ ((I × C) × (I × C))))

structure Nodes (I C : Type*) (E : I → Type*) where
  arrival : (k : I × C) → Rates (E k.1)
  departure : (k : I × C) → Rates (E k.1)
  remainder : (i : I) → Rates (E i)
  capacity : I → ℝ≥0

variable (S : Nodes I C E) (R : Routing (I × C)) (e traffic : I × C → ℝ≥0)
  (w : (i : I) → E i → ℝ≥0∞)

/-- Local conditions can be checked on isolated nodes driven at their total traffic rates. -/
structure LocalBalance : Prop where
  arrival_total : ∀ k x,total (S.arrival k) x=1
  bound : ∀ i x,total (S.remainder i) x + ∑ c,total (S.departure (i,c)) x=S.capacity i
  removal : ∀ k x,push (w k.1) (S.departure k) x=(traffic k:ℝ≥0∞)*w k.1 x
  balance : ∀ i x,push (w i) (S.remainder i) x + ∑ c,(traffic (i,c):ℝ≥0∞)*push (w i) (S.arrival (i,c)) x
    = (S.capacity i:ℝ≥0∞)*w i x

noncomputable abbrev admission (k : I × C) := lift k.1 (S.arrival k)
noncomputable abbrev removal (k : I × C) := lift k.1 (S.departure k)

/-- The intermediate state of a routed event has already lost the departing customer. -/
noncomputable def rates : Label I C → Rates (∀ i,E i)
  | .inl i => lift i (S.remainder i)
  | .inr (.inl k) => fun x y => (e k:ℝ≥0∞)*admission S k x y
  | .inr (.inr (.inl k)) => fun x y => (R.exitProb k:ℝ≥0∞)*removal S k x y
  | .inr (.inr (.inr (k,l))) => fun x y => (R.route k l:ℝ≥0∞)*thenRate (removal S k) (admission S l) x y

noncomputable def speed := (∑ i,S.capacity i) + ∑ k,e k

omit [DecidableEq I] in
theorem sum_labels {M : Type*} [AddCommMonoid M] (g : Label I C → M) :
    ∑ l,g l=(∑ i,g (.inl i))+((∑ k,g (.inr (.inl k)))+
      ((∑ k,g (.inr (.inr (.inl k))))+∑ k,∑ l,g (.inr (.inr (.inr (k,l)))))) := by
  simp only [Label,Fintype.sum_sum_type,Fintype.sum_prod_type (f := fun p : (I × C) × (I × C) => _)]

omit [DecidableEq I] in
private theorem route_one (k : I × C) : (R.exitProb k:ℝ≥0∞)+∑ l,(R.route k l:ℝ≥0∞)=1 := by
  rw [← ENNReal.ofNNReal_finsetSum,← ENNReal.coe_add,← ENNReal.coe_one,ENNReal.coe_inj,add_comm]
  exact_mod_cast R.row_sum k

omit [DecidableEq I] in
private theorem routed_traffic (t : R.Traffic e traffic) (k : I × C) :
    (e k:ℝ≥0∞)+∑ j,(traffic j:ℝ≥0∞)*(R.route j k:ℝ≥0∞)=traffic k := by
  simp only [← ENNReal.coe_mul,← ENNReal.ofNNReal_finsetSum,← ENNReal.coe_add,ENNReal.coe_inj]
  exact_mod_cast (t k).symm

theorem tot_scale {F : Type*} (a : ℝ≥0∞) (K : Rates F) (x : F) :
    total (fun u v => a*K u v) x=a*total K x := ENNReal.tsum_mul_left

theorem push_scale {F : Type*} (v : F → ℝ≥0∞) (a : ℝ≥0∞) (K : Rates F) (y : F) :
    push v (fun u z => a*K u z) y=a*push v K y := by
  unfold push; simp only [mul_left_comm (v _),ENNReal.tsum_mul_left]

variable {S traffic w} (b : LocalBalance S traffic w)
include b

theorem row_total (x : ∀ i,E i) : ∑ l,total (rates S R e l) x=speed S e := by
  rw [sum_labels]; simp only [rates,tot_scale,total_then _ _ (fun z => (total_lift _ _ z).trans (b.arrival_total _ _)),
    total_lift,b.arrival_total,mul_one]
  have exits : (∑ k,(R.exitProb k:ℝ≥0∞)*total (S.departure k) (x k.1))+
      (∑ k,∑ l,(R.route k l:ℝ≥0∞)*total (S.departure k) (x k.1))=∑ k,total (S.departure k) (x k.1) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_mul,← add_mul,route_one,one_mul]
  rw [exits,Fintype.sum_prod_type (f := fun k => total (S.departure k) (x k.1)),add_comm (∑ k,(e k:ℝ≥0∞)),← add_assoc,
    ← Finset.sum_add_distrib]
  simp only [b.bound,speed,ENNReal.coe_add,ENNReal.ofNNReal_finsetSum]

theorem removed (k : I × C) (y : ∀ i,E i) :
    push (product w) (removal S k) y=(traffic k:ℝ≥0∞)*product w y := by
  rw [push_lift,b.removal,split w k.1 y]; ac_rfl

theorem transfer (k l : I × C) (y : ∀ i,E i) :
    push (product w) (thenRate (removal S k) (admission S l)) y=
      (traffic k:ℝ≥0∞)*push (product w) (admission S l) y := by
  rw [push_then,show push (product w) (removal S k)=fun u => (traffic k:ℝ≥0∞)*product w u from funext (removed b k)]
  unfold push; simp only [mul_assoc,ENNReal.tsum_mul_left]

theorem flux_balance (t : R.Traffic e traffic) (y : ∀ i,E i) :
    ∑ l,push (product w) (rates S R e l) y=(speed S e:ℝ≥0∞)*product w y := by
  rw [sum_labels]; simp only [rates,push_scale,removed b,transfer b]
  let A := fun k => push (product w) (admission S k) y
  let H := fun i => push (product w) (lift i (S.remainder i)) y
  let W := product w y
  have routed : (∑ k,(e k:ℝ≥0∞)*A k)+(∑ k,∑ l,(R.route k l:ℝ≥0∞)*((traffic k:ℝ≥0∞)*A l)) =
      ∑ l,(traffic l:ℝ≥0∞)*A l := by
    rw [Finset.sum_comm (f := fun k l => (R.route k l:ℝ≥0∞)*((traffic k:ℝ≥0∞)*A l)),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    simp only [mul_left_comm (R.route _ _:ℝ≥0∞),← mul_assoc]; rw [← Finset.sum_mul,← add_mul,routed_traffic R e traffic t]
  have extFlow : ∑ k,(R.exitProb k:ℝ≥0∞)*((traffic k:ℝ≥0∞)*W)=(∑ k,(e k:ℝ≥0∞))*W := by
    have hx : ∑ k,(traffic k:ℝ≥0∞)*(R.exitProb k:ℝ≥0∞)=∑ k,(e k:ℝ≥0∞) := by
      simp only [← ENNReal.coe_mul,← ENNReal.ofNNReal_finsetSum,ENNReal.coe_inj]; exact_mod_cast R.exit_flow t
    simp only [mul_left_comm (R.exitProb _:ℝ≥0∞),← mul_assoc]; rw [← Finset.sum_mul,hx]
  have nodes : (∑ i,H i)+(∑ l,(traffic l:ℝ≥0∞)*A l)=(∑ i,(S.capacity i:ℝ≥0∞))*W := by
    rw [Fintype.sum_prod_type,← Finset.sum_add_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [H,A,W,admission]; rw [push_lift,split w i y]
    simp only [push_lift,mul_left_comm (traffic (_,_):ℝ≥0∞)]; rw [← Finset.mul_sum,← mul_add,b.balance]; ac_rfl
  change (∑ i,H i)+((∑ k,(e k:ℝ≥0∞)*A k)+((∑ k,(R.exitProb k:ℝ≥0∞)*((traffic k:ℝ≥0∞)*W))+
    ∑ k,∑ l,(R.route k l:ℝ≥0∞)*((traffic k:ℝ≥0∞)*A l)))=_
  rw [extFlow,add_comm ((∑ k,(e k:ℝ≥0∞))*W),← add_assoc (∑ k,(e k:ℝ≥0∞)*A k),routed,← add_assoc,nodes,← add_mul]
  simp [speed,W]

end LeanQueueingTheory.Network.RoutedNodes
