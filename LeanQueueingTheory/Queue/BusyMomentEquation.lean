import LeanQueueingTheory.Probability.DiscountAverages
import Mathlib.Probability.Moments.Variance

/-! # Moments implied by the M/G/1 busy-period Laplace equation

At scale q the service transform is evaluated at k=q+r(1-β(q)).
Positive integral remainders justify both moment limits for heavy-tailed
services, with only the corresponding service moment assumed finite.
-/
namespace LeanQueueingTheory.Queue.BusyService
open MeasureTheory Filter Set Probability.Discount ProbabilityTheory
open scoped NNReal Topology
variable (B D : Measure ℝ≥0) [IsProbabilityMeasure B] [IsProbabilityMeasure D] (r : ℝ≥0)

private noncomputable def scale (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private theorem scale_pos (n : ℕ) : 0<scale n := by unfold scale; positivity
private theorem scale_zero : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def shifted (n : ℕ) := scale n + (r:ℝ)*(1-lst D (scale n))
private theorem shifted_pos (n : ℕ) : 0<shifted D r n := add_pos_of_pos_of_nonneg (scale_pos n)
  (mul_nonneg r.coe_nonneg (sub_nonneg.mpr (lst_range D (scale_pos n).le).2))

private theorem shifted_zero : Tendsto (shifted D r) atTop (𝓝 0) := by
  have h:=lst_limit D (fun n => (scale_pos n).le) scale_zero
  change Tendsto (fun n => scale n + (r:ℝ)*(1-lst D (scale n))) atTop (𝓝 0)
  simpa using scale_zero.add ((h.const_sub 1).const_mul (r:ℝ))

variable (fix : ∀ q : ℝ,0<q → lst D q=lst B (q+(r:ℝ)*(1-lst D q)))
  (hm : Integrable (fun x : ℝ≥0 => (x:ℝ)) B)
  (stable : (r:ℝ)*(∫ x : ℝ≥0,(x:ℝ) ∂B)<1)

include fix in
private theorem scales (n : ℕ) :
    let q:=scale n
    let k:=shifted D r n
    q*momentAverage D 0 q=k*momentAverage B 0 k ∧
    k*(1-(r:ℝ)*momentAverage B 0 k)=q := by
  intro q k
  have hd:=first_average D (scale_pos n)
  have hb:=first_average B (shifted_pos D r n)
  have eq:lst D q=lst B k:=fix q (scale_pos n)
  change q*momentAverage D 0 q=1-lst D q at hd
  change k*momentAverage B 0 k=1-lst B k at hb
  have shift : k=q+(r:ℝ)*(1-lst D q) := rfl
  constructor
  · rw [hd,hb,eq]
  · linear_combination shift - r*hb - r*eq

omit [IsProbabilityMeasure B] in
include hm in
private theorem service_first : Tendsto (fun n => momentAverage B 0 (shifted D r n)) atTop (𝓝 (∫ x : ℝ≥0,(x:ℝ) ∂B)) := by
  have hi : Integrable (fun x : ℝ≥0 => remainder 0 0 (id x)) B := by simpa [first_zero] using hm
  simpa [Probability.Discount.average,first_zero] using (average_limit B id measurable_id hi (fun n => (shifted_pos D r n).le) (shifted_zero D r))

include fix hm stable in
private theorem scale_ratio :
    Tendsto (fun n => shifted D r n/scale n) atTop (𝓝 (1/(1-(r:ℝ)*(∫ x : ℝ≥0,(x:ℝ) ∂B)))) := by
  have ll:=(tendsto_const_nhds (x := (1:ℝ))).div (((service_first B D r hm).const_mul (r:ℝ)).const_sub 1) (sub_pos.mpr stable).ne'
  apply ll.congr; intro n
  have h:=(scales B D r fix n).2
  have pos : 0<1-(r:ℝ)*momentAverage B 0 (shifted D r n) := pos_of_mul_pos_right (h ▸ scale_pos n) (shifted_pos D r n).le
  apply (div_eq_div_iff pos.ne' (scale_pos n).ne').mpr
  simpa [mul_comm] using h.symm

include fix hm stable in
theorem mean_from_transform :
    Integrable (fun x : ℝ≥0 => (x:ℝ)) D ∧
      (∫ x : ℝ≥0,(x:ℝ) ∂D)=(∫ x : ℝ≥0,(x:ℝ) ∂B)/(1-(r:ℝ)*(∫ x : ℝ≥0,(x:ℝ) ∂B)) := by
  have ratio:=scale_ratio B D r fix hm stable
  have ll:=(service_first B D r hm).mul ratio
  have val (n : ℕ) : momentAverage B 0 (shifted D r n)*(shifted D r n/scale n)=momentAverage D 0 (scale n) := by
    have h:=(scales B D r fix n).1; field_simp [(scale_pos n).ne']; linarith
  have lim:=ll.congr val
  have result:=recover D id measurable_id (fun n => (scale_pos n).le) scale_zero (fun n => first_integrable D (scale_pos n)) lim
  simpa [Probability.Discount.average,first_zero,div_eq_mul_inv] using result

include fix hm stable in
theorem second_from_transform (hs : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) B) :
    Integrable (fun x : ℝ≥0 => (x:ℝ)^2) D ∧
      (∫ x : ℝ≥0,(x:ℝ)^2 ∂D)=(∫ x : ℝ≥0,(x:ℝ)^2 ∂B)/(1-(r:ℝ)*(∫ x : ℝ≥0,(x:ℝ) ∂B))^3 := by
  let h:=∫ x : ℝ≥0,(x:ℝ) ∂B
  let d:=1-(r:ℝ)*h
  have hd : 0<d := sub_pos.mpr stable
  obtain ⟨int,mean⟩:=mean_from_transform B D r fix hm stable
  change (∫ x : ℝ≥0,(x:ℝ) ∂D)=h/d at mean
  have H : Integrable (fun x : ℝ≥0 => remainder 1 0 (id x)) B := by simpa [second_zero] using hs.div_const 2
  have ll := average_limit B id measurable_id H (fun n => (shifted_pos D r n).le) (shifted_zero D r)
  have ratio:=scale_ratio B D r fix hm stable
  have product:= (ll.mul (ratio.pow 2)).div_const d
  have val (n : ℕ) : momentAverage B 1 (shifted D r n)*(shifted D r n/scale n)^2/d=momentAverage D 1 (scale n) := by
    let q:=scale n; let k:=shifted D r n
    have qpos : 0<q := scale_pos n
    have a:=second_average D int qpos
    have b:=second_average B hm (shifted_pos D r n)
    have c:=(scales B D r fix n).1
    have off : k=q+(r:ℝ)*(q*momentAverage D 0 q) := by change q+(r:ℝ)*(1-lst D q)=_; rw [first_average D qpos]
    change q*momentAverage D 1 q=_-momentAverage D 0 q at a
    change k*momentAverage B 1 k=h-momentAverage B 0 k at b
    change q*momentAverage D 0 q=k*momentAverage B 0 k at c
    change momentAverage B 1 k*(k/q)^2/d=momentAverage D 1 q
    rw [mean] at a
    have da : d*q*momentAverage D 1 q=h-d*momentAverage D 0 q := by field_simp [hd.ne'] at a; linarith
    field_simp [hd.ne',qpos.ne']
    dsimp only [d] at da ⊢
    linear_combination k*b + q*da*(-1) + c + h*off
  have limit := product.congr val
  obtain ⟨int2,raw⟩ := recover D id measurable_id (fun n => (scale_pos n).le) scale_zero (fun n => second_integrable D int (scale_pos n)) limit
  simp only [Probability.Discount.average,second_zero,id_eq,integral_div] at int2 raw
  refine ⟨?_,?_⟩
  · convert! int2.const_mul 2 using 1; ext x; ring
  · change _=_/d^3
    change (∫ x : ℝ≥0,(x:ℝ)^2 ∂D)/2=((∫ x : ℝ≥0,(x:ℝ)^2 ∂B)/2)*(1/d)^2/d at raw
    field_simp [hd.ne'] at raw ⊢; linarith

end LeanQueueingTheory.Queue.BusyService
