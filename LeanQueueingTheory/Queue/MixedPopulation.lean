import LeanQueueingTheory.Queue.MixedDelayLoss
import LeanQueueingTheory.Markov.EventDrift

/-! # The two-dimensional population chain of a shared delay/loss server pool -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss
open Markov MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
abbrev Population (s : ℕ) := ℕ × Fin (s+1)

structure Pool (s : ℕ) where
  delayArrival : ℝ≥0
  lossArrival : ℝ≥0
  delayService : ℝ≥0
  lossService : ℝ≥0
  servers_pos : 0<s
  delay_pos : 0<delayService
  loss_pos : 0<lossService

namespace Pool
variable {s : ℕ} (P : Pool s)

def up (j : Fin (s+1)) : Fin (s+1) := ⟨min (j.val+1) s,by omega⟩
def down (j : Fin (s+1)) : Fin (s+1) := ⟨j.val-1,by omega⟩

noncomputable def events : BoundedEvents (Population s) (Fin 4) where
  rate x := ![P.delayArrival,if x.1+x.2.val<s then P.lossArrival else 0,
    (min x.1 (s-x.2.val):ℕ)*P.delayService,(x.2.val:ℝ≥0)*P.lossService]
  move x := ![(x.1+1,x.2),(x.1,up x.2),(x.1-1,x.2),(x.1,down x.2)]
  speed := 1+P.delayArrival+P.lossArrival+s*P.delayService+s*P.lossService
  positive := by positivity
  bound x := by
    simp only [Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three]
    change P.delayArrival + (if x.1+x.2.val<s then P.lossArrival else 0) +
      (min x.1 (s-x.2.val):ℕ)*P.delayService + (x.2.val:ℝ≥0)*P.lossService ≤ _
    have h1 : (min x.1 (s-x.2.val):ℕ) ≤ s := (min_le_right ..).trans (Nat.sub_le ..)
    have h2 : x.2.val≤s := by omega
    have hl : (if x.1+x.2.val<s then P.lossArrival else 0)≤P.lossArrival := by split <;> simp
    calc
      _ ≤ P.delayArrival+P.lossArrival+s*P.delayService+s*P.lossService := by gcongr
      _ ≤ _ := by grw [le_add_left (a := P.delayArrival) (b := 1) le_rfl]

theorem generator (f : Population s → ℝ) (x : Population s) : P.events.generator f x =
    P.delayArrival*(f (x.1+1,x.2)-f x) +
      (if x.1+x.2.val<s then (P.lossArrival:ℝ) else 0)*(f (x.1,up x.2)-f x) +
      ((min x.1 (s-x.2.val):ℕ):ℝ)*P.delayService*(f (x.1-1,x.2)-f x) +
      (x.2.val:ℝ)*P.lossService*(f (x.1,down x.2)-f x) := by
  simp only [BoundedEvents.generator,events,Fin.sum_univ_four]
  change _+((if _ then P.lossArrival else 0):ℝ≥0).toReal*_+
    (((min x.1 (s-x.2.val):ℕ):ℝ≥0)*P.delayService).toReal*_+((x.2.val:ℝ≥0)*P.lossService).toReal*_ = _
  rw [apply_ite NNReal.toReal]; rfl

noncomputable def weight (A B : ℝ≥0) (x : Population s) := A^x.1*B^x.2.val

private theorem full_weight {A B : ℝ≥0} (ha : 0<A) (hb : 0<B) (x : Population s) (full : s≤x.1)
    (same : (P.delayService:ℝ)*(1-(A:ℝ)⁻¹)=(P.lossService:ℝ)*(1-(B:ℝ)⁻¹)) :
    P.events.generator (fun i => (weight A B i:ℝ)) x =
      (P.delayArrival*((A:ℝ)-1)-(s:ℝ)*P.delayService*(1-(A:ℝ)⁻¹))*(weight A B x:ℝ) := by
  obtain ⟨i,j⟩ := x
  have hi : 0 < i :=  P.servers_pos.trans_le full
  have hj : j.val≤s := by omega
  have count : ((s-j.val:ℕ):ℝ)=s-(j.val:ℝ) := Nat.cast_sub hj
  have back (a : ℝ) (h : 0<a) (n : ℕ) (hn : 0<n) : a^(n-1:ℕ)=a^n*a⁻¹ := by
    rcases n with _|n; · omega
    simp [pow_succ,h.ne']
  have death : (j.val:ℝ)*P.lossService*((A:ℝ)^i*(B:ℝ)^(j.val-1:ℕ)-(A:ℝ)^i*(B:ℝ)^j.val) =
      -(j.val:ℝ)*(P.lossService*(1-(B:ℝ)⁻¹))*((A:ℝ)^i*(B:ℝ)^j.val) := by
    by_cases hz : j.val=0
    · simp [hz]
    · rw [back (B:ℝ) (show (0:ℝ)<B from hb) j.val (Nat.pos_of_ne_zero hz)]; ring
  rw [P.generator]; simp only [weight,NNReal.coe_mul,NNReal.coe_pow,down]
  rw [if_neg (by omega),zero_mul,add_zero,min_eq_right (by omega),count,back (A:ℝ) (show (0:ℝ)<A from ha) i hi,death,←same,pow_succ]
  ring

private theorem tilt (stable : P.delayArrival<s*P.delayService) :
    ∃ A B : ℝ≥0, 1<A ∧ 0<B ∧
      (P.delayService:ℝ)*(1-(A:ℝ)⁻¹)=(P.lossService:ℝ)*(1-(B:ℝ)⁻¹) ∧
      P.delayArrival*((A:ℝ)-1)<(s:ℝ)*P.delayService*(1-(A:ℝ)⁻¹) := by
  let r : ℝ := P.delayArrival
  let u : ℝ := P.delayService
  let v : ℝ := P.lossService
  let c : ℝ := s*u
  have hu : 0<u := P.delay_pos
  have hv : 0<v := P.loss_pos
  have hc : 0<c := mul_pos (Nat.cast_pos.mpr P.servers_pos) hu
  have hr : r<c := stable
  let δ := min (1/2:ℝ) (min ((c-r)/(2*c)) (v/(2*u)))
  have hδ : 0<δ := lt_min (by norm_num) (lt_min (div_pos (sub_pos.mpr hr) (by positivity)) (div_pos hv (by positivity)))
  have h₁ : δ<1 := (min_le_left ..).trans_lt (by norm_num)
  have h₂ : δ*(2*u)≤v := (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  have h₃ : δ*(2*c)≤c-r := (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_left ..))
  have hb : 0<1-(u*δ)/v := by rw [sub_pos,div_lt_one hv]; nlinarith
  let A : ℝ≥0 := ⟨(1-δ)⁻¹,inv_nonneg.mpr (sub_pos.mpr h₁).le⟩
  let B : ℝ≥0 := ⟨(1-u*δ/v)⁻¹,inv_nonneg.mpr hb.le⟩
  refine ⟨A,B,?_,?_,?_,?_⟩
  · change 1<(1-δ)⁻¹; exact (one_lt_inv₀ (sub_pos.mpr h₁)).mpr (by linarith)
  · exact inv_pos.mpr hb
  · change u*(1-((1-δ)⁻¹)⁻¹)=v*(1-((1-u*δ/v)⁻¹)⁻¹)
    field_simp; ring
  · change r*((1-δ)⁻¹-1)<c*(1-((1-δ)⁻¹)⁻¹)
    rw [inv_inv,sub_sub_cancel]
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr h₁)).mp
    rw [mul_assoc,sub_mul,inv_mul_cancel₀ (sub_pos.mpr h₁).ne',one_mul,sub_sub_cancel]
    nlinarith only [mul_pos hδ (show 0<c*(1-δ)-r by nlinarith only [h₃,hr])]

/-- Existence for arbitrary positive and unequal service rates. A full pool cannot admit
new loss customers, and the correct exponential test weights their population separately. -/
theorem stable_stationary (stable : P.delayArrival<s*P.delayService) :
    ∃ (π : Measure (Population s)) (A B M : ℝ≥0), 1<A ∧ 0<B ∧ IsProbabilityMeasure π ∧ P.events.kernel.Invariant π ∧
      (∀ t, (Uniformization.transition P.events.kernel P.events.speed t).Invariant π) ∧
      ∀ i,π.real {i} ≤ (M:ℝ)/(weight A B i:ℝ) := by
  classical
  obtain ⟨A,B,ha,hb,same,neg⟩ := P.tilt stable
  have a0 : 0<A := zero_lt_one.trans ha
  have summ := (summable_geometric_of_lt_one (inv_nonneg.mpr (show (0:ℝ)≤A from A.coe_nonneg))
    ((inv_lt_one₀ (show (0:ℝ)<A from a0)).mpr ha)).mul_of_nonneg
    (f := fun n : ℕ => (A:ℝ)⁻¹^n) (g := fun j : Fin (s+1) => (B:ℝ)⁻¹^j.val)
    ((hasSum_fintype _).summable) (fun _ => by positivity) (fun _ => by positivity)
  have tail : Summable (fun i : Population s => (weight A B i:ℝ)⁻¹) := by
    simpa only [weight,NNReal.coe_mul,NNReal.coe_pow,mul_inv,inv_pow] using summ
  let bad : Finset (Population s) := (Finset.range s) ×ˢ Finset.univ
  obtain ⟨π,M,hπ,hK,hT,bound⟩ := P.events.geometric_stationary (0,0) (weight A B)
    (fun i => mul_pos (pow_pos a0 _) (pow_pos hb _)) tail bad _ (sub_pos.mpr neg) (by
      intro i hi; have full : s ≤ i.1 :=  by simpa [bad] using hi
      rw [P.full_weight a0 hb i full same]; linarith)
  exact ⟨π,A,B,M,ha,hb,hπ,hK,hT,bound⟩

end Pool
end LeanQueueingTheory.Queue.MixedDelayLoss
