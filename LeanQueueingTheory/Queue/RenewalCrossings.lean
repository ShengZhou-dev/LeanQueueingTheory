import LeanQueueingTheory.Queue.RenewalServers
import LeanQueueingTheory.Markov.PoissonOccupation

/-! # Level crossings and calendar time between actual GI/M/s arrivals -/
namespace LeanQueueingTheory.Queue.RenewalServers
open MeasureTheory ProbabilityTheory Set Markov Probability.Randomization
open scoped NNReal ENNReal
variable (s : ℕ) (hs : 0<s)

private noncomputable def down (j : ℕ) : ℝ≥0∞ := (unitInterval.toNNReal (busy s hs (j+1)):ℝ≥0∞)

private theorem cut (j x : ℕ) :
    proposal s hs x (Ioi j)+({j+1}:Set ℕ).indicator (fun _ => down s hs j) x=
      (Ioi j).indicator (fun _ => (1:ℝ≥0∞)) x := by
  change bernoulliMeasure _ _ _ (Ioi j)+_=_
  rw [bernoulliMeasure_apply _ measurableSet_Ioi]
  rcases lt_trichotomy x (j+1) with lt|eq|gt
  · have one : x-1≤j := by omega
    have two : x≤j := by omega
    simp [indicator,lt.ne,not_lt.mpr one,not_lt.mpr two]
  · subst x
    simp [indicator,down,←ENNReal.coe_add]
  · have one : j<x-1 := by omega
    have two : j<x := by omega
    simp [indicator,gt.ne',one,two]

private theorem cut_step (m j x : ℕ) :
    (proposal s hs^(m+1)) x (Ioi j)+down s hs j*(proposal s hs^m) x {j+1}=(proposal s hs^m) x (Ioi j) := by
  let K:=proposal s hs; let μ:=(K^m) x
  have step : (K^(m+1)) x (Ioi j)=∫⁻ y,K y (Ioi j) ∂μ := by rw [pow_succ']; exact Kernel.comp_apply' K (K^m) x measurableSet_Ioi
  change (K^(m+1)) x (Ioi j)+down s hs j*μ {j+1}=μ (Ioi j)
  rw [step,←Measure.restrict_apply_univ (μ := μ) (s := {j+1})]
  have ind : (∫⁻ y,({j+1}:Set ℕ).indicator (fun _ => down s hs j) y ∂μ)=down s hs j*(μ.restrict {j+1}) univ := by
    rw [lintegral_indicator (measurableSet_singleton _),lintegral_const]
  rw [←ind,←lintegral_add_left (K.measurable_coe measurableSet_Ioi)]
  simp_rw [show ∀ y,K y (Ioi j)+({j+1}:Set ℕ).indicator (fun _ => down s hs j) y=_ from cut s hs j]
  exact lintegral_indicator_one measurableSet_Ioi

private theorem cut_steps (m j x : ℕ) :
    (proposal s hs^m) x (Ioi j)+down s hs j*(∑ l ∈ Finset.range m,(proposal s hs^l) x {j+1})=
      (Ioi j).indicator (fun _ => (1:ℝ≥0∞)) x := by
  induction m with
  | zero => simp only [pow_zero,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]; exact Measure.dirac_apply' _ measurableSet_Ioi
  | succ m ih =>
    rw [Finset.sum_range_succ,mul_add,add_comm (down s hs j * ∑ l ∈ Finset.range m, _),←add_assoc,cut_step,ih]

private theorem prefix_integral (P : Measure ℕ) (f : ℕ → ℝ≥0∞) :
    (∫⁻ m,∑ l ∈ Finset.range m,f l ∂P)=∑' l,P (Ioi l)*f l := by
  have eq (m : ℕ) : (∑ l ∈ Finset.range m,f l)=∑' l,(Ioi l).indicator (fun _ => f l) m := by
    rw [tsum_eq_sum (s := Finset.range m) (fun l h => indicator_of_notMem (show m∉Ioi l from (fun e => h (Finset.mem_range.mpr e))) _)]
    exact Finset.sum_congr rfl fun l h => (indicator_of_mem (show m∈Ioi l from Finset.mem_range.mp h) (fun _ => f l)).symm
  simp_rw [eq]; rw [lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable)]
  simp [lintegral_indicator measurableSet_Ioi,mul_comm]

noncomputable def sojourn (g : ℝ≥0) (A : Measure ℝ≥0) (i : ℕ) (D : Set ℕ) :=
  ∫⁻ t : ℝ≥0,∫⁻ u : ℝ in Ioc 0 (t:ℝ),Uniformization.transition (proposal s hs) g u.toNNReal (i+1) D ∂volume ∂A

theorem cycle_balance (g : ℝ≥0) (A : Measure ℝ≥0) [IsProbabilityMeasure A] (i j : ℕ) :
    atArrival s hs (arrivals g ∘ₘ A) i (Ioi j)+
      (down s hs j*(g:ℝ≥0∞))*sojourn s hs g A i {j+1}=(Ici j).indicator (fun _ => (1:ℝ≥0∞)) i := by
  let P:=arrivals g ∘ₘ A
  let K:=proposal s hs
  change Uniformization.mix K P (i+1) (Ioi j)+_=_
  rw [Uniformization.mix_apply _ _ _ measurableSet_Ioi,mul_assoc,sojourn,Uniformization.random_occupation,←prefix_integral,
    ←lintegral_const_mul _ Measurable.of_discrete,←lintegral_add_left Measurable.of_discrete]
  have eq (m : ℕ) : (K^m) (i+1) (Ioi j)+down s hs j*(∑ l ∈ Finset.range m,(K^l) (i+1) {j+1})=
      (Ioi j).indicator (fun _ => (1:ℝ≥0∞)) (i+1) := cut_steps s hs m j (i+1)
  change (∫⁻ m,(K^m) (i+1) (Ioi j)+down s hs j*(∑ l ∈ Finset.range m,(K^l) (i+1) {j+1}) ∂P)=_
  simp_rw [eq]; simp [indicator,P]

theorem calendar_flux (μ : ℝ≥0) (A : Measure ℝ≥0) [IsProbabilityMeasure A] (q : Measure ℕ) [IsProbabilityMeasure q]
    (inv : (atArrival s hs (arrivals ((s:ℝ≥0)*μ) ∘ₘ A)).Invariant q) (j : ℕ) :
    let g:ℝ≥0 := (s:ℝ≥0)*μ
    (((min (j+1) s:ℕ):ℝ≥0∞)*μ)*(∫⁻ i,sojourn s hs g A i {j+1} ∂q)=q {j} := by
  intro g
  let K:=atArrival s hs (arrivals g ∘ₘ A)
  have pre : (∫⁻ i,K i (Ioi j) ∂q)=q (Ioi j) :=
    (Measure.bind_apply measurableSet_Ioi K.aemeasurable).symm.trans (congrArg (fun u : Measure ℕ => u (Ioi j)) inv)
  have decomp : q (Ici j)=q (Ioi j)+q {j} := by
    have e : Ici j=Ioi j ∪ {j} := by ext n; simp
    rw [e,measure_union (disjoint_left.mpr (by rintro n h rfl; exact (lt_irrefl n (show n<n from h)))) (measurableSet_singleton _)]
  have balance := lintegral_congr (μ := q) (fun i => cycle_balance s hs g A i j)
  change (∫⁻ i,K i (Ioi j)+(down s hs j*g)*sojourn s hs g A i {j+1} ∂q)=_ at balance
  have above : (∫⁻ i,(Ici j).indicator (fun _ => (1:ℝ≥0∞)) i ∂q)=q (Ici j) := lintegral_indicator_one measurableSet_Ici
  rw [lintegral_add_left (K.measurable_coe measurableSet_Ioi),pre,lintegral_const_mul _ Measurable.of_discrete,above,decomp] at balance
  have rate : down s hs j*(g:ℝ≥0∞)=((min (j+1) s:ℕ):ℝ≥0∞)*μ := by
    rw [down,←ENNReal.coe_mul,←ENNReal.coe_natCast,←ENNReal.coe_mul,ENNReal.coe_inj]
    apply NNReal.eq
    change (busy s hs (j+1):ℝ)*((s:ℝ)*μ)=((min (j+1) s:ℕ):ℝ)*μ
    rw [mul_comm]; exact service_rate s hs μ _
  rw [rate] at balance
  exact (ENNReal.add_right_inj (measure_ne_top q _)).mp balance

end LeanQueueingTheory.Queue.RenewalServers
