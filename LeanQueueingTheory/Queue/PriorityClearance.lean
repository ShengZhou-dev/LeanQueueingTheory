import LeanQueueingTheory.Queue.PriorityTrace

/-! # The mean time until a tagged customer's eligible work clears -/
namespace LeanQueueingTheory.Queue.Priority.Countdown.Trace
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Measure ℝ≥0} [IsProbabilityMeasure B] {r : ℝ}
  (T : Trace P B r) (hr : 0<r) (hB : Integrable (fun b : ℝ≥0 => (b:ℝ)) B)
  (stable : r*moment B<1) (finite : T.work 0≠⊤)
include hr hB stable finite

private theorem bound_total : (∫⁻ w,T.elapsed w ∂P)≤ENNReal.ofReal ((T.work 0).toReal/(1-r*moment B)) := by
  let ρ:=ENNReal.ofReal r*massMean B
  have fe:=ofReal_integral_eq_lintegral_ofReal hB (ae_of_all _ fun x => x.coe_nonneg)
  have fs : massMean B≠⊤ := by simpa only [massMean,ENNReal.ofReal_coe_nnreal] using fe.symm.trans_ne ENNReal.ofReal_ne_top
  have fr : ρ≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fs
  have real : ρ.toReal=r*moment B := by simp [ρ,massMean_real,hr.le]
  let S (n : ℕ):=∑ k ∈ Finset.range n,T.time k
  have fin (n : ℕ) : T.work n≠⊤ ∧ S n≠⊤ := by
    induction n with
    | zero => exact ⟨finite,by simp [S]⟩
    | succ n ih =>
      have le : T.time n≤T.work n := lintegral_mono fun w => ENNReal.coe_le_coe.mpr (min_le_left ..)
      have ft : T.time n≠⊤ := (le.trans_lt ih.1.lt_top).ne
      have ss : S (n+1)≠⊤ := by dsimp only [S]; rw [Finset.sum_range_succ]; exact ENNReal.add_ne_top.mpr ⟨ih.2,ft⟩
      have eq : T.work (n+1)+S (n+1)=T.work 0+ρ*S (n+1) := T.budget hr (n+1)
      exact ⟨(ENNReal.add_ne_top.mp (eq.trans_ne (ENNReal.add_ne_top.mpr ⟨finite,ENNReal.mul_ne_top fr ss⟩))).1,ss⟩
  change (∫⁻ w,∑' n,T.spent n w ∂P)≤_
  rw [lintegral_tsum (fun n => (T.spent_meas n).aemeasurable),ENNReal.tsum_eq_iSup_nat]
  apply iSup_le; intro n
  change S n≤_
  have eq : T.work n+S n=T.work 0+ρ*S n := T.budget hr n
  have re:=congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_add (fin n).1 (fin n).2,ENNReal.toReal_add finite (ENNReal.mul_ne_top fr (fin n).2),ENNReal.toReal_mul,real] at re
  rw [←ENNReal.ofReal_toReal (fin n).2]
  apply ENNReal.ofReal_le_ofReal; apply (le_div_iff₀ (sub_pos.mpr stable)).mpr
  linarith [(T.work n).toReal_nonneg]

theorem clearing_mean (proper : ∀ᵐ w ∂P,∑' n,(T.gap n w:ℝ≥0∞)=⊤) :
    (∀ᵐ w ∂P,∃ n,T.left n w=0) ∧
    (∫⁻ w,T.elapsed w ∂P)=ENNReal.ofReal ((T.work 0).toReal/(1-r*moment B)) := by
  let e:=∫⁻ w,T.elapsed w ∂P
  have ef : e≠⊤ := ((T.bound_total hr hB stable finite).trans_lt ENNReal.ofReal_lt_top).ne
  have pathfin:=ae_lt_top T.elapsed_meas ef
  have hit : ∀ᵐ w ∂P,∃ n,T.left n w=0 := by
    filter_upwards [proper,pathfin,ae_all_iff.mpr T.update] with w hw he upd
    by_contra! pos
    have full (n : ℕ) : T.spent n w=(T.gap n w:ℝ≥0∞) := by
      have lt : T.gap n w<T.left n w := by by_contra h; exact pos (n+1) ((upd n).trans (if_neg h))
      simp [spent,min_eq_right lt.le]
    change (∑' n,T.spent n w)<⊤ at he
    simp_rw [full] at he; exact he.ne hw
  have drained : ∀ᵐ w ∂P,T.elapsed w=(T.left 0 w:ℝ≥0∞)+∑' n,T.added n w := by
    filter_upwards [hit,T.truncated,ae_all_iff.mpr T.update] with w ⟨n,hn⟩ trunc upd
    have stop (k : ℕ) (le : n≤k) : T.left k w=0 := by
      induction k,le using Nat.le_induction with
      | base => exact hn
      | succ k _ ih => simp [upd,ih,next]
    have d0 (k : ℕ) (hk : k∉Finset.range n) : T.spent k w=0 := by simp [spent,stop k (by simpa using hk)]
    have b0 (k : ℕ) (hk : k∉Finset.range n) : T.added k w=0 := by simp [added,stop k (by simpa using hk),overtaking]
    rw [elapsed,tsum_eq_sum d0,tsum_eq_sum b0]; simpa [hn] using trunc n
  have val:=lintegral_congr_ae drained
  rw [lintegral_add_left (T.ml 0).coe_nnreal_ennreal,lintegral_tsum (fun n => (T.added_meas n).aemeasurable)] at val
  simp only [T.compensation hr] at val
  change e=T.work 0+∑' n,(ENNReal.ofReal r*massMean B)*T.time n at val
  rw [ENNReal.tsum_mul_left] at val
  have elapsed_eq : e=∑' n,T.time n := lintegral_tsum (fun n => (T.spent_meas n).aemeasurable)
  change e=T.work 0+(ENNReal.ofReal r*massMean B)*(∑' n,T.time n) at val
  rw [←elapsed_eq] at val
  have fin := (ENNReal.add_ne_top.mp (val.symm.trans_ne ef)).2
  have re:=congrArg ENNReal.toReal val
  rw [ENNReal.toReal_add finite fin,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le,massMean_real] at re
  refine ⟨hit,?_⟩
  change e=_
  rw [←ENNReal.ofReal_toReal ef]
  congr 1; apply (eq_div_iff (sub_pos.mpr stable).ne').mpr; linarith

end LeanQueueingTheory.Queue.Priority.Countdown.Trace
