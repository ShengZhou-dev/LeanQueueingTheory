import LeanQueueingTheory.Queue.PoissonDrain
import Mathlib.Probability.HasLaw

/-! # The M/G/1 workload mean from its stationary arrival recursion

One arrival adds an independent service mark; until the next independent
exponential gap the server drains work at unit speed. The fixed-law premise
concerns this physical recursion and assumes no workload moment.
-/
namespace LeanQueueingTheory.Queue.PoissonDrain
open MeasureTheory ProbabilityTheory Set Filter Real Probability.Discount
open scoped NNReal Topology

abbrev Before := (ℝ≥0 × ℝ≥0) × ℝ
noncomputable def next (z : Before) := remaining (z.1.1+z.1.2) z.2
def Invariant (W B : Measure ℝ≥0) (r : ℝ) :=
  HasLaw next W ((W.prod B).prod (expMeasure r))

variable (W B : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure B] {r : ℝ} (hr : 0<r) (inv : Invariant W B r)

private theorem sum_transform (s : ℝ) :
    (∫ y : ℝ≥0 × ℝ≥0,exp (-s*(y.1+y.2:ℝ≥0)) ∂W.prod B)=lst W s*lst B s := by
  simp only [NNReal.coe_add,mul_add,exp_add]; exact integral_prod_mul (fun x : ℝ≥0 => exp (-s*x)) (fun x : ℝ≥0 => exp (-s*x))

include hr inv in
theorem epoch_balance {s : ℝ} (hs : 0<s) :
    lst W s*(1-r*momentAverage B 0 s)=lst W r*lst B r := by
  let := isProbabilityMeasure_expMeasure hr
  let Q:=(W.prod B).prod (expMeasure r)
  let f (z : Before):=exp (-s*(next z:ℝ))
  have mf : Measurable f := by unfold f next remaining; fun_prop
  have hi : Integrable f Q := Integrable.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun z => exp_bound hs.le (next z))
  have same : (∫ z,f z ∂Q)=lst W s := inv.integral_comp (f := fun x : ℝ≥0 => exp (-s*x)) (by fun_prop)
  have eq (y : ℝ≥0 × ℝ≥0) : (r-s)*(∫ a,f (y,a) ∂expMeasure r)=r*exp (-s*(y.1+y.2:ℝ≥0))-s*exp (-r*(y.1+y.2:ℝ≥0)) :=
    gap_transform hr s (y.1+y.2)
  have isum {v : ℝ} (hv : 0≤v) : Integrable (fun y : ℝ≥0 × ℝ≥0 => exp (-v*(y.1+y.2:ℝ≥0))) (W.prod B) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => exp_bound hv (y.1+y.2))
  have e:=integral_congr_ae (μ := W.prod B) (ae_of_all _ eq)
  rw [integral_const_mul,←integral_prod _ hi,same,integral_sub ((isum hs.le).const_mul r) ((isum hr.le).const_mul s),
    integral_const_mul,integral_const_mul,sum_transform,sum_transform] at e
  have factor:=first_average B hs
  apply mul_left_cancel₀ hs.ne'
  linear_combination -e - r*(lst W s)*factor

include hr inv in
theorem workload_mean (hm : Integrable (fun x : ℝ≥0 => (x:ℝ)) B)
    (h2 : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) B) (stable : r*(∫ x : ℝ≥0,(x:ℝ) ∂B)<1) :
    Integrable (fun x : ℝ≥0 => (x:ℝ)) W ∧
      (∫ x : ℝ≥0,(x:ℝ) ∂W)=r*(∫ x : ℝ≥0,(x:ℝ)^2 ∂B)/(2*(1-r*(∫ x : ℝ≥0,(x:ℝ) ∂B))) := by
  let a (n : ℕ):=1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<a n := by dsimp [a]; positivity
  have zero : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let h:=∫ x : ℝ≥0,(x:ℝ) ∂B
  let b:=∫ x : ℝ≥0,(x:ℝ)^2 ∂B
  have l1 : Tendsto (fun n => momentAverage B 0 (a n)) atTop (𝓝 h) := by
    have hi : Integrable (fun x : ℝ≥0 => remainder 0 0 (id x)) B := by simpa [first_zero] using hm
    simpa [momentAverage,Probability.Discount.average,first_zero,h] using (average_limit B id measurable_id hi (fun n => (pos n).le) zero)
  have l2 : Tendsto (fun n => momentAverage B 1 (a n)) atTop (𝓝 (b/2)) := by
    have hi : Integrable (fun x : ℝ≥0 => remainder 1 0 (id x)) B := by simpa [second_zero] using h2.div_const 2
    simpa [momentAverage,Probability.Discount.average,second_zero,b,integral_div] using (average_limit B id measurable_id hi (fun n => (pos n).le) zero)
  have spare := (l1.const_mul r).const_sub 1
  have idle : 1-r*h=lst W r*lst B r := by
    have ll:=(lst_limit W (fun n => (pos n).le) zero).mul spare
    have eq (n : ℕ):=epoch_balance W B hr inv (pos n)
    simp only [eq,one_mul] at ll; exact tendsto_nhds_unique ll tendsto_const_nhds
  have l:= (l2.const_mul r).div spare (sub_pos.mpr stable).ne'
  have eventually := lt_mem_nhds (sub_pos.mpr stable) |> spare.eventually
  have limit : Tendsto (fun n => momentAverage W 0 (a n)) atTop (𝓝 (r*(b/2)/(1-r*h))) := by
    apply l.congr'
    filter_upwards [eventually] with n dn
    have bal:=(epoch_balance W B hr inv (pos n)).trans idle.symm
    have f:=first_average W (pos n); have t:=second_average B hm (pos n)
    change a n*momentAverage B 1 (a n)=h-momentAverage B 0 (a n) at t
    apply (div_eq_iff (ne_of_gt dn)).mpr
    apply mul_left_cancel₀ (pos n).ne'
    linear_combination r*t - (1-r*momentAverage B 0 (a n))*f + bal
  have ret:=recover W id measurable_id (fun n => (pos n).le) zero (fun n => first_integrable W (pos n)) limit
  simp only [Probability.Discount.average,first_zero,id_eq] at ret
  exact ⟨ret.1,ret.2.trans (by dsimp [b,h]; field_simp [(sub_pos.mpr stable).ne'])⟩

end LeanQueueingTheory.Queue.PoissonDrain
