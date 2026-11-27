import LeanQueueingTheory.Network.BCMPPhases

/-! # Phase service at a stack, a processor-sharing center, or an infinite-server center

Inserting a customer and selecting one unit of service effort are paired
by the stationary weight. A phase change selects the old position and
inserts the new phase without changing the customer's routing class.
-/
namespace LeanQueueingTheory.Network.BCMP
open NodeTransfer RoutedNodes
open scoped ENNReal NNReal

structure Positions (A E : Type*) where
  insert : A → Rates E
  serve : A → Rates E

namespace Positions
variable {C P E : Type*} [Fintype C] [Fintype P] (S : Positions (C × P) E)
  (ph : C → Phases P) (v : C → ℝ≥0) (w : E → ℝ≥0∞)

noncomputable def load (a : C × P) := (v a.1:ℝ≥0∞)*(ph a.1).time a.2

structure Paired : Prop where
  row : ∀ a x,total (S.insert a) x=1
  edge : ∀ a x y,w x*S.serve a x y=load ph v a*w y*S.insert a y x

noncomputable def center : Station C E where
  enter c x y := ∑ j,(ph c).start j*S.insert (c,j) x y
  leave c x y := ∑ i,(ph c).finish i*S.serve (c,i) x y
  phase x y := ∑ c,∑ i,∑ j,(ph c).move i j*thenRate (S.serve (c,i)) (S.insert (c,j)) x y

variable {S ph v w} (H : Paired S ph v w)
include H

omit [Fintype C] in
theorem departure (a : C × P) (y : E) : push w (S.serve a) y=load ph v a*w y := by
  simp only [push,H.edge,ENNReal.tsum_mul_left,show ∑' x,S.insert a y x=1 from H.row a y,mul_one]

omit [Fintype C] in
theorem admission_flow (a : C × P) (y : E) :
    load ph v a*push w (S.insert a) y=w y*total (S.serve a) y := by
  simp only [push,total,←ENNReal.tsum_mul_left]; apply tsum_congr; intro x
  rw [H.edge]; ac_rfl

omit [Fintype C] in
private theorem phase_flow (a b : C × P) (y : E) :
    push w (thenRate (S.serve a) (S.insert b)) y=load ph v a*push w (S.insert b) y := by
  rw [push_then,show push w (S.serve a)=_ from funext (departure H a)]
  simp only [push,mul_assoc,ENNReal.tsum_mul_left]

omit [Fintype C] in
private theorem class_flow (c : C) (y : E) :
    (∑ i,∑ j,(ph c).move i j*(load ph v (c,i)*push w (S.insert (c,j)) y))+
        (v c:ℝ≥0∞)*(∑ j,(ph c).start j*push w (S.insert (c,j)) y)=
      w y*((∑ i,∑ j,(ph c).move i j*total (S.serve (c,i)) y)+
        ∑ i,(ph c).finish i*total (S.serve (c,i)) y) := by
  rw [Finset.sum_comm,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  let A := push w (S.insert (c,j)) y
  let D := total (S.serve (c,j)) y
  have factor (i : P) : (ph c).move i j*(load ph v (c,i)*A)=
      ((ph c).time i*(ph c).move i j)*((v c:ℝ≥0∞)*A) := by unfold load; ac_rfl
  change (∑ i,(ph c).move i j*(load ph v (c,i)*A))+(v c:ℝ≥0∞)*((ph c).start j*A)=
    w y*((∑ k,(ph c).move j k*D)+(ph c).finish j*D)
  simp only [factor,←Finset.sum_mul]
  rw [mul_left_comm (v c:ℝ≥0∞),←add_mul,add_comm _ ((ph c).start j),
    (ph c).phase_sum,←add_mul,add_comm _ ((ph c).finish j)]
  calc
    _ = ((ph c).finish j+∑ k,(ph c).move j k)*(load ph v (c,j)*A) := by unfold load; ac_rfl
    _ = _ := by rw [admission_flow H (c,j) y]; dsimp only [D]; ac_rfl

theorem balanced : Balanced (S.center ph) v w := by
  constructor
  · intro c x; simp only [center,sum_row,tot_scale,H.row,mul_one,(ph c).start_sum]
  · intro c y
    simp only [center,sum_push,push_scale,departure H,load]
    have each (i : P) : (ph c).finish i*((v c:ℝ≥0∞)*(ph c).time i*w y)=
        ((ph c).time i*(ph c).finish i)*((v c:ℝ≥0∞)*w y) := by ac_rfl
    rw [show (∑ i,(ph c).finish i*((v c:ℝ≥0∞)*(ph c).time i*w y))=_
      from Finset.sum_congr rfl (fun i _ => each i),←Finset.sum_mul,(ph c).exit_sum,one_mul]
  · intro y
    simp only [center,sum_push,sum_row,push_scale,tot_scale,phase_flow H,total_then _ _ (H.row _)]
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => class_flow H c y)

end Positions
end LeanQueueingTheory.Network.BCMP
