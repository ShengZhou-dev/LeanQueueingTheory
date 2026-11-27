import LeanQueueingTheory.Queue.PriorityDiscipline
import LeanQueueingTheory.Queue.PriorityOrder

/-! # The cost of a priority order from the actual class waits -/
namespace LeanQueueingTheory.Queue.Priority
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {ι Ω A Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Ξ]

private theorem price_sum (ρ c w : ι → ℝ) (R z : ℝ) (l : List ι)
    (means : ∀ (k : ℕ) (hk : k<l.length),w l[k]=R/((z-((l.take k).map ρ).sum)*(z-((l.take (k+1)).map ρ).sum))) :
    (l.map (fun i => c i*w i)).sum=scheduleCost ρ c R z l := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    have first:=means 0 (by simp)
    simp only [List.take_zero,List.map_nil,List.sum_nil,sub_zero,List.take_succ_cons,
      List.map_cons,List.sum_cons,add_zero,List.getElem_cons_zero] at first
    simp only [List.map_cons,List.sum_cons,scheduleCost,first]
    congr 1
    apply ih
    intro k hk
    have e:=means (k+1) (by simpa using hk)
    simp only [List.getElem_cons_succ,List.take_succ_cons,List.map_cons,List.sum_cons] at e
    simpa only [sub_add_eq_sub_sub] using e

variable {P : Measure Ω} {C : Records P ℕ}
theorem StrictSystem.cost (ρ c w : ι → ℝ) (l : List ι) (Q : StrictSystem P C l.length A Ξ)
    (stable : load C.intensity l.length<1)
    (rates : ∀ (k : ℕ) (hk : k<l.length),ρ l[k]=C.intensity k)
    (waits : ∀ (k : ℕ) (hk : k<l.length),w l[k]=moment (C.wait k)) :
    (l.map (fun i => c i*w i)).sum=scheduleCost ρ c (C.residual (Finset.range l.length)) 1 l := by
  have part (k : ℕ) (hk : k≤l.length) : ((l.take k).map ρ).sum=load C.intensity k := by
    induction k with
    | zero => simp [load]
    | succ k ih =>
      rw [←List.take_concat_get' l k hk,List.map_append,List.sum_append,ih (by omega),load_step]
      simp [rates k hk]
  apply price_sum
  intro k hk
  rw [part k hk.le,part (k+1) hk,waits k hk,Q.class_mean stable k hk]

/-- The two objectives can use the waits of two different stationary
systems. Each is identified with its own schedule by StrictSystem.cost. -/
theorem optimal_observed_cost [LinearOrder ι] {ρ c w₁ w₂ : ι → ℝ} {R : ℝ}
    (loads : ∀ i,0<ρ i) (res : 0≤R) (order : Antitone (fun i => c i/ρ i))
    {best any : List ι} (perm : best.Perm any) (sorted : best.Pairwise (·≤·)) (stable : (any.map ρ).sum<1)
    (first : (best.map (fun i => c i*w₁ i)).sum=scheduleCost ρ c R 1 best)
    (second : (any.map (fun i => c i*w₂ i)).sum=scheduleCost ρ c R 1 any) :
    (best.map (fun i => c i*w₁ i)).sum≤(any.map (fun i => c i*w₂ i)).sum := by
  rw [first,second]
  exact ratio_order_optimal loads res order best any perm sorted 1 stable

/-- Compare two service orders applied to the same class loads and residual
term, with each waiting-time mean derived from its own queue paths. -/
theorem optimal_priority [LinearOrder ι] {ρ c w₁ w₂ : ι → ℝ} {best any : List ι}
    {P₁ P₂ : Measure Ω} {C₁ : Records P₁ ℕ} {C₂ : Records P₂ ℕ}
    (Q₁ : StrictSystem P₁ C₁ best.length A Ξ) (Q₂ : StrictSystem P₂ C₂ any.length A Ξ)
    (rates₁ : ∀ (k : ℕ) (hk : k<best.length),ρ best[k]=C₁.intensity k)
    (rates₂ : ∀ (k : ℕ) (hk : k<any.length),ρ any[k]=C₂.intensity k)
    (wait₁ : ∀ (k : ℕ) (hk : k<best.length),w₁ best[k]=moment (C₁.wait k))
    (wait₂ : ∀ (k : ℕ) (hk : k<any.length),w₂ any[k]=moment (C₂.wait k))
    (s₁ : load C₁.intensity best.length<1) (s₂ : load C₂.intensity any.length<1)
    (loads : ∀ i,0<ρ i) (order : Antitone (fun i => c i/ρ i))
    (perm : best.Perm any) (sorted : best.Pairwise (·≤·)) (stable : (any.map ρ).sum<1)
    (same : C₁.residual (Finset.range best.length)=C₂.residual (Finset.range any.length)) :
    (best.map (fun i => c i*w₁ i)).sum≤(any.map (fun i => c i*w₂ i)).sum := by
  have nn : 0≤C₂.residual (Finset.range any.length) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (C₂.rate i).coe_nonneg (div_nonneg (integral_nonneg (fun x => sq_nonneg _)) (by norm_num))
  exact optimal_observed_cost loads nn order perm sorted stable
    (same ▸ Q₁.cost ρ c w₁ best s₁ rates₁ wait₁) (Q₂.cost ρ c w₂ any s₂ rates₂ wait₂)

/-- Equal Poisson rates 1/8 and known deterministic sizes 1 and 2. With
short jobs first, forgetting the size labels gives customer-average wait
13/28, while the aggregate FCFS wait is 1/2. -/
theorem size_priority_counterexample :
    let R : ℝ := ((1/8)*1^2+(1/8)*2^2)/2
    let a : ℝ := (1/8)*1
    let b : ℝ := (1/8)*2
    let Ws := R/(1-a)
    let Wl := R/((1-a)*(1-a-b))
    (Ws+Wl)/2=13/28 ∧ R/(1-a-b)=1/2 ∧ (Ws+Wl)/2<R/(1-a-b) := by norm_num

end LeanQueueingTheory.Queue.Priority
