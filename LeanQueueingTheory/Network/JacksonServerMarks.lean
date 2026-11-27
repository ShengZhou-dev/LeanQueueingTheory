import LeanQueueingTheory.Network.JacksonProcess
import LeanQueueingTheory.ContinuousTime.ClockIndependence
import Mathlib.Order.Interval.Finset.Fin

/-! # Independent server opportunities and routing marks in an open Jackson network -/
namespace LeanQueueingTheory.Network.Jackson.Servers
open MeasureTheory ProbabilityTheory Markov
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Server (s : I → ℕ) := (i : I) × Fin (s i)
abbrev Source (s : I → ℕ) := I ⊕ Server s
abbrev Mark (s : I → ℕ) := Option (Source s) × Option I

def routeWeight (R : Routing I) (i : I) : Option I → ℝ≥0
  | none => R.exitProb i
  | some j => R.route i j

noncomputable def routePMF (R : Routing I) (i : I) : PMF (Option I) :=
  PMF.ofFintype (fun d => (routeWeight R i d:ℝ≥0∞)) (by
    rw [←ENNReal.ofNNReal_finsetSum,Fintype.sum_option]
    have row : R.exitProb i + ∑ j, R.route i j = 1 := by rw [add_comm]; exact_mod_cast R.row_sum i
    exact_mod_cast row)

def sourceRate (e v : I → ℝ≥0) (s : I → ℕ) : Source s → ℝ≥0
  | .inl i => e i
  | .inr ⟨i,_⟩ => v i

noncomputable def proposals (R : Routing I) (e v : I → ℝ≥0) (s : I → ℕ) : BoundedEvents Unit (Source s) where
  rate _ := sourceRate e v s
  move _ _ := ()
  speed := (events R e v s).speed
  positive := (events R e v s).positive
  bound _ := by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    simp [sourceRate,events]

noncomputable def destination (R : Routing I) {s : I → ℕ} : Option (Source s) → PMF (Option I)
  | some (.inr ⟨i,_⟩) => routePMF R i
  | _ => PMF.pure none

noncomputable def marked (R : Routing I) (e v : I → ℝ≥0) (s : I → ℕ) : PMF (Mark s) :=
  ((proposals R e v s).labels ()).bind (fun c => (destination R c).map (Prod.mk c))

theorem source_law (R : Routing I) (e v : I → ℝ≥0) (s : I → ℕ) :
    (marked R e v s).map Prod.fst = (proposals R e v s).labels () := by
  rw [marked,PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]
  have h (c : Option (Source s)) : (destination R c).map (fun _ => c) = PMF.pure c :=
    PMF.map_const _ _
  simp_rw [h]; exact PMF.bind_pure _

def routed (i : I) : Option I → Label I
  | none => .inr (.inl i)
  | some j => .inr (.inr (i,j))

def select {s : I → ℕ} (n : I → ℕ) : Mark s → Option (Label I)
  | (none,_) => none
  | (some (.inl i),_) => some (.inl i)
  | (some (.inr ⟨i,k⟩),d) => if k.val<n i then some (routed i d) else none

theorem active_sum (s n : ℕ) (b : ℝ≥0∞) : (∑ j : Fin s, if j.val<n then b else 0) = (min n s : ℕ)*b := by
  by_cases h : n<s
  · let k : Fin s := ⟨n,h⟩
    have e : Finset.univ.filter (fun j : Fin s => j.val<n) = Finset.Iio k := by ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]; rfl
    rw [←Finset.sum_filter,e,Finset.sum_const,Fin.card_Iio,nsmul_eq_mul,Nat.min_eq_left h.le]
  · have le : s≤n := Nat.le_of_not_gt h
    simp [fun j : Fin s => j.isLt.trans_le le,Nat.min_eq_right le]

noncomputable def destMass (R : Routing I) (i : I) : Label I → ℝ≥0∞
  | .inl _ => 0
  | .inr (.inl j) => if j=i then R.exitProb i else 0
  | .inr (.inr (a,b)) => if a=i then R.route i b else 0

theorem routed_mass (R : Routing I) (i : I) (l : Label I) :
    ((routePMF R i).map (fun d => some (routed i d))) (some l) = destMass R i l := by
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_option]
  rcases l with j | j | ⟨a,b⟩
  · simp [routed,destMass]
  · simp [routed,destMass,routePMF,routeWeight]
  · by_cases e : a=i
    · subst a; simp [routed,destMass,routePMF,routeWeight]
    · simp [routed,destMass,e]

noncomputable def activeMass (R : Routing I) {s : I → ℕ} (n : I → ℕ) (l : Label I) : Option (Source s) → ℝ≥0∞
  | none => 0
  | some (.inl i) => if l=Sum.inl i then 1 else 0
  | some (.inr ⟨i,k⟩) => if k.val<n i then destMass R i l else 0

theorem tagged_mass (R : Routing I) {s : I → ℕ} (n : I → ℕ) (l : Label I) (c : Option (Source s)) :
    ((destination R c).map (fun d => select n (c,d))) (some l) = activeMass R n l c := by
  rcases c with _|i|⟨i,k⟩
  · simp [select,destination,PMF.pure_map,PMF.pure_apply,activeMass]
  · simp [select,destination,PMF.pure_map,PMF.pure_apply,activeMass]
  · by_cases h : k.val<n i
    · simpa only [destination,select,if_pos h,activeMass] using routed_mass R i l
    · simp only [select,if_neg h,activeMass]
      rw [show ((destination R (some (.inr ⟨i,k⟩))).map fun _ => (none : Option (Label I))) = PMF.pure none
        from PMF.map_const _ _,PMF.pure_apply]; simp

theorem scaled_label (R : Routing I) (e v : I → ℝ≥0) (s : I → ℕ) (n : I → ℕ) (l : Label I) :
    ((marked R e v s).map (select n)) (some l)*(proposals R e v s).speed =
      ((events R e v s).rate n l : ℝ≥0∞) := by
  let J := proposals R e v s
  have W (c) : J.labels () c * (J.speed:ℝ≥0∞) = J.intensity () c := by
    change ((J.intensity () c/J.speed:ℝ≥0):ℝ≥0∞) * (J.speed:ℝ≥0∞) = _
    rw [←ENNReal.coe_mul,div_mul_cancel₀ _ J.positive.ne']
  rw [marked,PMF.map_bind,PMF.bind_apply,tsum_fintype,Finset.sum_mul]
  simp_rw [PMF.map_comp,Function.comp_def,tagged_mass]
  change (∑ c, J.labels () c * activeMass R n l c * J.speed)=_
  simp_rw [mul_right_comm (J.labels () _) _ (J.speed:ℝ≥0∞),W]
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [activeMass,mul_zero,zero_add,BoundedEvents.intensity,proposals,sourceRate,J,mul_ite,mul_one]
  simp_rw [active_sum]
  have castMin (u t : ℕ) : (↑(min u t) : ℝ≥0∞) = min (u:ℝ≥0∞) (t:ℝ≥0∞) := by
    rcases le_total u t with h|h
    · rw [min_eq_left h,min_eq_left (Nat.cast_le.mpr h)]
    · rw [min_eq_right h,min_eq_right (Nat.cast_le.mpr h)]
  rcases l with j|j|⟨a,b⟩
  · simp [destMass,events,rate]
  · simp [destMass,events,rate,service,mul_ite,mul_assoc,castMin]
  · simp [destMass,events,rate,service,mul_ite,mul_assoc,castMin]

end LeanQueueingTheory.Network.Jackson.Servers
