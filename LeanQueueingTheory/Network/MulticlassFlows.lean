import LeanQueueingTheory.Network.PopulationGate
import LeanQueueingTheory.Network.RoutedNodes

/-! # Network flow balance with unbounded local rates and chain-dependent entry

An independent routing decision can change a customer's station and service
class while preserving its routing chain. Arrival rates in each chain may
subsequently be multiplied by a population-dependent factor.
-/
namespace LeanQueueingTheory.Network.RoutedNodes
open NodeTransfer PopulationGate
open scoped ENNReal NNReal
variable {I C G : Type*} [Fintype I] [Fintype C] [DecidableEq I] [Fintype G] [DecidableEq G] {E : I → Type*}
  (S : Nodes I C E) (R : Routing (I × C)) (e traffic : I × C → ℝ≥0) (w : (i : I) → E i → ℝ≥0∞)

/-- The remainder now contains physical internal transitions. Its row total
and the service completion intensities may grow with the local state. -/
structure ServiceBalance : Prop where
  admission : ∀ k x,total (S.arrival k) x=1
  departure : ∀ k x,push (w k.1) (S.departure k) x=(traffic k:ℝ≥0∞)*w k.1 x
  phase : ∀ i x,push (w i) (S.remainder i) x + ∑ c,(traffic (i,c):ℝ≥0∞)*push (w i) (S.arrival (i,c)) x=
    w i x*(total (S.remainder i) x+∑ c,total (S.departure (i,c)) x)

variable (chain : I × C → G)

private noncomputable def group {M : Type*} [AddCommMonoid M] (v : I × C → M) (c : G) :=
  ∑ k,if chain k=c then v k else 0

omit [DecidableEq I] in
private theorem group_sum {M : Type*} [AddCommMonoid M] (v : I × C → M) : ∑ c,group chain v c=∑ k,v k := by
  unfold group; rw [Finset.sum_comm]; simp

noncomputable def mechanisms : Mechanisms (∀ i,E i) G where
  input c x y := group chain (fun k => (e k:ℝ≥0∞)*admission S k x y) c
  exit c x y := group chain (fun k => (R.exitProb k:ℝ≥0∞)*removal S k x y) c
  within x y := (∑ i,lift i (S.remainder i) x y)+∑ k,∑ l,(R.route k l:ℝ≥0∞)*thenRate (removal S k) (admission S l) x y
  source := group chain e

theorem sum_row {A J : Type*} [Fintype J] (K : J → Rates A) (x : A) :
    total (fun s z => ∑ k,K k s z) x=∑ k,total (K k) x := Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

theorem sum_push {A J : Type*} [Fintype J] (p : A → ℝ≥0∞) (K : J → Rates A) (y : A) :
    push p (fun s z => ∑ k,K k s z) y=∑ k,push p (K k) y := by
  unfold push; simp only [Finset.mul_sum,Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

omit [Fintype G] [DecidableEq I] in
private theorem group_row {A : Type*} (K : I × C → Rates A) (c : G) (x : A) :
    total (fun s z => group chain (fun k => K k s z) c) x=group chain (fun k => total (K k) x) c := by
  unfold group; rw [sum_row]; apply Finset.sum_congr rfl; intro k _
  by_cases h : chain k=c <;> simp [h,total]

omit [Fintype G] [DecidableEq I] in
private theorem group_push {A : Type*} (p : A → ℝ≥0∞) (K : I × C → Rates A) (c : G) (y : A) :
    push p (fun s z => group chain (fun k => K k s z) c) y=group chain (fun k => push p (K k) y) c := by
  unfold group; rw [sum_push]; apply Finset.sum_congr rfl; intro k _
  by_cases h : chain k=c <;> simp [h,push]

omit [Fintype G] [DecidableEq I] in
theorem chain_exit (t : R.Traffic e traffic) (route : ∀ k l,chain k≠chain l → R.route k l=0) (c : G) :
    group chain (fun k => traffic k*R.exitProb k) c=group chain e c := by
  let inC (k) := if chain k=c then e k else 0
  let vC (k) := if chain k=c then traffic k else 0
  have tr : R.Traffic inC vC := by
    intro l; by_cases hl : chain l=c
    · simp only [inC,vC,if_pos hl]
      rw [t l]; congr 1; apply Finset.sum_congr rfl; intro k _
      by_cases hk : chain k=c
      · simp [hk]
      · simp [hk,route k l (by simpa [hl] using hk)]
    · simp only [inC,vC,if_neg hl,NNReal.coe_zero,zero_add]
      symm; apply Finset.sum_eq_zero; intro k _; by_cases hk : chain k=c
      · simp [hk,route k l (by simpa [hk] using Ne.symm hl)]
      · simp [hk]
  have sum : ∑ k,vC k*R.exitProb k=∑ k,inC k := by exact_mod_cast R.exit_flow tr
  simpa [group,vC,inC,ite_zero_mul] using sum

variable {S traffic w} (b : ServiceBalance S traffic w)
include b

omit [Fintype G] [DecidableEq G] in
theorem service_removal (k : I × C) (x : ∀ i,E i) :
    push (product w) (removal S k) x=(traffic k:ℝ≥0∞)*product w x := by
  rw [push_lift,b.departure,split w k.1 x]; ac_rfl

omit [Fintype G] [DecidableEq G] in
private theorem service_transfer (k l : I × C) (x : ∀ i,E i) :
    push (product w) (thenRate (removal S k) (admission S l)) x=(traffic k:ℝ≥0∞)*push (product w) (admission S l) x := by
  rw [push_then,show push (product w) (removal S k)=_ from funext (service_removal b k)]
  unfold push; simp only [mul_assoc,ENNReal.tsum_mul_left]

omit [Fintype I] [Fintype C] [DecidableEq I] b in
private theorem row_add {A : Type*} (K L : Rates A) (x : A) :
    total (fun u v => K u v+L u v) x=total K x+total L x := ENNReal.tsum_add

omit [Fintype I] [Fintype C] [DecidableEq I] b in
private theorem push_add {A : Type*} (p : A → ℝ≥0∞) (K L : Rates A) (x : A) :
    push p (fun u v => K u v+L u v) x=push p K x+push p L x := by simp only [push,mul_add,ENNReal.tsum_add]

theorem network_flows (t : R.Traffic e traffic) (route : ∀ k l,chain k≠chain l → R.route k l=0) :
    Flows (mechanisms S R e chain) (product w) := by
  let W := product w
  let A := admission S
  let D := removal S
  constructor
  · intro c x; dsimp only [mechanisms]; rw [group_row]
    simp only [tot_scale,total_lift,b.admission,mul_one,group,ENNReal.ofNNReal_finsetSum]
    apply Finset.sum_congr rfl; intro k _; by_cases h : chain k=c <;> simp [h]
  · intro c y; dsimp only [mechanisms]; rw [group_push,← chain_exit R e traffic chain t route c]
    simp only [push_scale,service_removal b,group,ENNReal.ofNNReal_finsetSum,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; by_cases h : chain k=c <;> simp [h]; ac_rfl
  · intro y
    let Ain (k) := push W (A k) y
    let rateD (k) := total (D k) y
    let H := fun i => lift i (S.remainder i)
    have rows : (∑ k,∑ l,(R.route k l:ℝ≥0∞)*rateD k)+(∑ k,(R.exitProb k:ℝ≥0∞)*rateD k)=∑ k,rateD k := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _
      have o : (∑ l,(R.route k l:ℝ≥0∞))+(R.exitProb k:ℝ≥0∞)=1 := by
        rw [←ENNReal.ofNNReal_finsetSum,←ENNReal.coe_add,←ENNReal.coe_one,ENNReal.coe_inj]; exact_mod_cast R.row_sum k
      rw [←Finset.sum_mul,←add_mul,o,one_mul]
    have cols : (∑ k,∑ l,(R.route k l:ℝ≥0∞)*((traffic k:ℝ≥0∞)*Ain l))+(∑ l,(e l:ℝ≥0∞)*Ain l)=∑ l,(traffic l:ℝ≥0∞)*Ain l := by
      rw [Finset.sum_comm,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro l _
      have eq : (∑ k,(traffic k:ℝ≥0∞)*(R.route k l:ℝ≥0∞))+(e l:ℝ≥0∞)=traffic l := by
        simp only [←ENNReal.coe_mul,←ENNReal.ofNNReal_finsetSum,←ENNReal.coe_add,ENNReal.coe_inj]; rw [add_comm]; exact_mod_cast (t l).symm
      simp only [mul_left_comm (R.route _ _:ℝ≥0∞),←mul_assoc]; rw [← Finset.sum_mul,←add_mul,eq]
    have ext (c : G) : push W ((mechanisms S R e chain).input c) y=group chain (fun l => (e l:ℝ≥0∞)*Ain l) c := by
      dsimp only [mechanisms]; rw [group_push]; simp only [push_scale]; rfl
    have leave (c : G) : total ((mechanisms S R e chain).exit c) y=group chain (fun k => (R.exitProb k:ℝ≥0∞)*rateD k) c := by
      dsimp only [mechanisms]; rw [group_row]; simp only [tot_scale]; rfl
    change push W (mechanisms S R e chain).within y+(∑ c,push W ((mechanisms S R e chain).input c) y)=
      W y*(total (mechanisms S R e chain).within y+∑ c,total ((mechanisms S R e chain).exit c) y)
    simp only [ext,leave,group_sum]
    dsimp only [mechanisms]
    have transit (k l) : push W (thenRate (removal S k) (admission S l)) y=(traffic k:ℝ≥0∞)*Ain l := service_transfer b k l y
    simp only [push_add,row_add,sum_row,sum_push,tot_scale,push_scale,total_then _ _ (fun z => (total_lift _ _ z).trans (b.admission _ _)),
      transit]
    change ((∑ i,push W (H i) y)+(∑ k,∑ l,(R.route k l:ℝ≥0∞)*((traffic k:ℝ≥0∞)*Ain l)))+_=
      W y*(((∑ i,total (H i) y)+(∑ k,∑ l,(R.route k l:ℝ≥0∞)*rateD k))+_)
    rw [add_assoc,cols,add_assoc,rows,Fintype.sum_prod_type (f := fun l => (traffic l:ℝ≥0∞)*Ain l),
      Fintype.sum_prod_type (f := rateD),←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [H,Ain,W,A,admission,rateD,D,removal]
    simp only [push_lift,total_lift,mul_left_comm (traffic (_,_):ℝ≥0∞)]
    rw [←Finset.mul_sum,←mul_add,b.phase,split w i y]; ac_rfl

end LeanQueueingTheory.Network.RoutedNodes
