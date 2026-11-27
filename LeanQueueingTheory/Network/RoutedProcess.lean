import LeanQueueingTheory.Network.RoutedNodes
import LeanQueueingTheory.Markov.MarkedReversal

/-! # The forward and reverse marked models of an open routing network -/
namespace LeanQueueingTheory.Network.RoutedNodes
open MeasureTheory ProbabilityTheory NodeTransfer Markov.MarkedRows
open scoped NNReal ENNReal
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] {E : I → Type*}
variable (S : Nodes I C E) (R : Routing (I × C)) (e traffic : I × C → ℝ≥0)
  (w : (i : I) → E i → ℝ≥0∞)

def fromOutside (f : I × C → Bool) : Label I C → Bool
  | .inr (.inl k) => f k
  | _ => false

def toOutside (g : I × C → Bool) : Label I C → Bool
  | .inr (.inr (.inl k)) => g k
  | _ => false

noncomputable def kept (f : I × C → Bool) (v : I × C → ℝ≥0) := ∑ k,if f k then v k else 0

omit [DecidableEq I] in
theorem kept_le (f : I × C → Bool) (v : I × C → ℝ≥0) : kept f v≤∑ k,v k :=
  Finset.sum_le_sum (fun k _ => by cases f k <;> simp)

noncomputable abbrev outward := fun k => traffic k*R.exitProb k

noncomputable def fraction (r c : ℝ≥0) (hc : 0<c) (h : r≤c) : unitInterval :=
  ⟨(r/c:ℝ≥0),NNReal.coe_nonneg _,by exact_mod_cast (div_le_one hc).mpr h⟩

theorem fraction_true {r c : ℝ≥0} (hc : 0<c) (h : r≤c) :
    Flags (fraction r c hc h) {true}=(c:ℝ≥0∞)⁻¹*(r:ℝ≥0∞) := by
  rw [flags_true]; change ((r/c:ℝ≥0):ℝ≥0∞)=_
  rw [ENNReal.coe_div hc.ne',div_eq_mul_inv,mul_comm]

omit [DecidableEq I] in
theorem input_bound (f : I × C → Bool) : kept f e≤speed S e := (kept_le f e).trans le_add_self

omit [DecidableEq I] in
theorem output_bound (t : R.Traffic e traffic) (g : I × C → Bool) : kept g (outward R traffic)≤speed S e := by
  have h : ∑ k,outward R traffic k=∑ k,e k := by exact_mod_cast R.exit_flow t
  exact (kept_le _ _).trans (h.le.trans le_add_self)

noncomputable def prob (l : Label I C) : Rates (∀ i,E i) := fun x y =>
  (speed S e:ℝ≥0∞)⁻¹*rates S R e l x y

private theorem prob_total (l : Label I C) (x : ∀ i,E i) :
    total (prob S R e l) x=(speed S e:ℝ≥0∞)⁻¹*total (rates S R e l) x := tot_scale _ _ _

private theorem prob_push (l : Label I C) (v : (∀ i,E i) → ℝ≥0∞) (y : ∀ i,E i) :
    push v (prob S R e l) y=(speed S e:ℝ≥0∞)⁻¹*push v (rates S R e l) y := push_scale _ _ _ _

variable {S traffic w} (b : LocalBalance S traffic w) (t : R.Traffic e traffic)
  (hc : 0<speed S e) (f g : I × C → Bool)
include b

include hc in
theorem unit_rows (x : ∀ i,E i) : ∑' l,total (prob S R e l) x=1 := by
  rw [tsum_fintype]; simp only [prob_total,← Finset.mul_sum,row_total R e b,ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top]

theorem input_rows (x : ∀ i,E i) : part (fromOutside f) true (fun l => total (prob S R e l) x)=
    (speed S e:ℝ≥0∞)⁻¹*(kept f e:ℝ≥0∞) := by
  rw [part,tsum_fintype,sum_labels]
  simp only [fromOutside,Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,zero_add,add_zero,
    prob_total,rates,tot_scale,total_lift,b.arrival_total,mul_one,kept,ENNReal.ofNNReal_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; by_cases h : f k=true <;> simp [h]

noncomputable def model : Model (∀ i,E i) (Label I C) :=
  ofRows (prob S R e) (fromOutside f) (toOutside g)
    (fraction (kept f e) (speed S e) hc (input_bound S e f))
    (unit_rows R e b hc) (fun x => (input_rows R e b f x).trans (fraction_true hc _).symm)

theorem out_flux (y : ∀ i,E i) : part (toOutside g) true (fun l => push (product w) (prob S R e l) y)=
    ((speed S e:ℝ≥0∞)⁻¹*(kept g (outward R traffic):ℝ≥0∞))*product w y := by
  rw [part,tsum_fintype,sum_labels]
  simp only [toOutside,Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,zero_add,add_zero,
    prob_push,rates,push_scale,removed b,kept,ENNReal.ofNNReal_finsetSum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  by_cases h : g k=true <;> simp [h,outward]; ac_rfl

include t hc
theorem balance : (model R e b hc f g).Balance (product w)
    (fraction (kept g (outward R traffic)) (speed S e) hc (output_bound S R e traffic t g)) := by
  constructor
  · intro y; change ∑' l,push (product w) (prob S R e l) y=_
    rw [tsum_fintype]; simp only [prob_push,← Finset.mul_sum,flux_balance R e b t,← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top,one_mul]
  · intro y; rw [fraction_true]; exact out_flux R e b g y

end LeanQueueingTheory.Network.RoutedNodes
