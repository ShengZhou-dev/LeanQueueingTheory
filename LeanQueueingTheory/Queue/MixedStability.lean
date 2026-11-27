import LeanQueueingTheory.Queue.MixedPopulation
import LeanQueueingTheory.Markov.StationaryTests

/-! # Necessity of the strict stability inequality for mixed delay/loss traffic -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
variable {s : ℕ} (P : Pool s)

noncomputable abbrev unitKernel := Uniformization.transition P.events.kernel P.events.speed 1

private theorem drain (x : Population s) :
    Relation.ReflTransGen (fun i j => 0 < P.unitKernel i {j}) x (0,0) := by
  by_cases hj : 0 < x.2.val
  · have step := P.events.positive_move x 3 (show 0 < (x.2.val:ℝ≥0)*P.lossService from
      mul_pos (Nat.cast_pos.mpr hj) P.loss_pos)
    exact (drain (x.1,down x.2)).head step
  · have jzero : x.2=0 := Fin.ext (by change x.2.val=0; omega)
    by_cases hi : 0 < x.1
    · have busy : 0 < min x.1 (s-x.2.val) := by simpa [jzero] using lt_min hi P.servers_pos
      have step := P.events.positive_move x 2 (show 0 < ((min x.1 (s-x.2.val):ℕ):ℝ≥0)*P.delayService from
        mul_pos (Nat.cast_pos.mpr busy) P.delay_pos)
      exact (drain (x.1-1,x.2)).head step
    · have origin : x=(0,0) := Prod.ext (by omega) jzero
      exact origin ▸ .refl
termination_by x.1+x.2.val
decreasing_by all_goals first | omega | (change _ + (_ - 1) < _; omega)

theorem empty_pos (π : Measure (Population s)) [IsProbabilityMeasure π]
    (inv : P.unitKernel.Invariant π) : 0 < π {(0,0)} := by
  obtain ⟨x,hx⟩ : ∃ x : Population s,0 < π {x} := by
    by_contra! z
    exact IsProbabilityMeasure.ne_zero π (Measure.ext_of_singleton (fun i => by simpa using (nonpos_iff_eq_zero.mp (z i))))
  exact invariant_positive _ π inv hx (P.drain x)

noncomputable def serving (x : Population s) : ℝ := ((min x.1 (s-x.2.val):ℕ):ℝ)

private theorem bounded (x : Population s) : serving x ∈ Icc 0 (s:ℝ) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  unfold serving
  exact_mod_cast (min_le_right x.1 (s-x.2.val)).trans (Nat.sub_le ..)

private def clip (k : ℕ) (x : Population s) : ℝ := ((min x.1 k:ℕ):ℝ)

private theorem clip_generator (k : ℕ) (x : Population s) : P.events.generator (clip k) x =
    (if x.1<k then (P.delayArrival:ℝ) else 0) - (if x.1≤k then serving x*P.delayService else 0) := by
  have up' : ((min (x.1+1) k:ℕ):ℝ)-((min x.1 k:ℕ):ℝ) = if x.1<k then 1 else 0 := by
    split_ifs with h
    · rw [min_eq_left (by omega),min_eq_left (by omega)]; push_cast; ring
    · rw [min_eq_right (by omega),min_eq_right (by omega)]; ring
  rw [P.generator]; simp only [clip,sub_self,mul_zero,add_zero,up']
  by_cases hi : x.1=0
  · simp [hi,serving]
  · by_cases hk : x.1≤k
    · have hdn : ((min (x.1-1) k:ℕ):ℝ)-((min x.1 k:ℕ):ℝ)= -1 := by
        rw [min_eq_left (by omega),min_eq_left hk,Nat.cast_sub (by omega : 1≤x.1)]; push_cast; ring
      rw [hdn,if_pos hk]; split_ifs <;> simp [serving,sub_eq_add_neg]
    · rw [min_eq_right (by omega : k≤x.1-1),min_eq_right (by omega : k≤x.1),if_neg hk,if_neg (by omega : ¬ x.1<k)]
      simp [show ¬ x.1<k by omega]

/-- Rate conservation for class one, also for stationary distributions whose mean
population has not yet been shown finite. -/
theorem delay_flow (π : Measure (Population s)) [IsProbabilityMeasure π] (inv : P.events.kernel.Invariant π) :
    (P.delayArrival:ℝ)=(∫ x,serving x ∂π)*P.delayService := by
  let F (k : ℕ) := P.events.generator (clip k)
  let G (x : Population s) := (P.delayArrival:ℝ)-serving x*P.delayService
  have zero (k : ℕ) : ∫ x,F k x ∂π=0 := by
    apply P.events.invariant_test π inv
    apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (k:ℝ) (.of_forall (fun x => ?_))
    change ‖((min x.1 k:ℕ):ℝ)‖≤k; rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast min_le_right ..
  have lim : Tendsto (fun k => ∫ x,F k x ∂π) atTop (𝓝 (∫ x,G x ∂π)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (P.delayArrival:ℝ)+s*P.delayService)
      (fun _ => Measurable.of_discrete.aestronglyMeasurable) (integrable_const _)
    · intro k; apply ae_of_all; intro x; dsimp only [F]; rw [P.clip_generator,Real.norm_eq_abs,abs_le]
      have a := (bounded x).1; have b := mul_le_mul_of_nonneg_right (bounded x).2 P.delayService.coe_nonneg
      have c := mul_nonneg a P.delayService.coe_nonneg
      split_ifs <;> constructor <;> linarith only [b,c,P.delayArrival.coe_nonneg]
    · apply ae_of_all; intro x; apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop x.1] with k hk
      simp [F,G,P.clip_generator,hk,hk.le]
  simp_rw [zero] at lim
  have eq := tendsto_nhds_unique tendsto_const_nhds lim
  have hserv : Integrable (serving (s := s)) π := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable s
    (.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (bounded x).1]; exact (bounded x).2))
  rw [show (∫ x,G x ∂π) = (P.delayArrival:ℝ)-(∫ x,serving x ∂π)*P.delayService by
    dsimp only [G]
    rw [integral_sub (integrable_const _) (hserv.mul_const _),integral_const,integral_mul_const]; simp] at eq
  linarith

/-- An invariant probability at all times exists exactly under the strict first-class
load condition. Positive service rates allow every state to reach the empty pool. -/
theorem stationary_iff : (∃ π : Measure (Population s), IsProbabilityMeasure π ∧
    ∀ t,(Uniformization.transition P.events.kernel P.events.speed t).Invariant π) ↔ P.delayArrival<s*P.delayService := by
  constructor
  · rintro ⟨π,hπ,hT⟩
    have inv := (Uniformization.invariant_iff _ P.events.positive π).mp hT
    have hflow := P.delay_flow π inv
    have idle (x : Population s) : 0 ≤ (s:ℝ)-serving x := sub_nonneg.mpr (bounded x).2
    have hs : Integrable (serving (s := s)) π := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable s
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (bounded x).1]; exact (bounded x).2)
    have hp := (integral_pos_iff_support_of_nonneg idle ((integrable_const _).sub hs)).mpr
      ((P.empty_pos π (hT 1)).trans_le (measure_mono (Set.singleton_subset_iff.mpr (by
        change (s:ℝ)-serving ((0,0):Population s) ≠ 0; simpa [serving] using P.servers_pos.ne'))))
    rw [integral_sub (integrable_const _) hs,integral_const] at hp
    change (P.delayArrival:ℝ)<(s:ℝ)*P.delayService; rw [hflow]
    exact mul_lt_mul_of_pos_right (by simpa using sub_pos.mp hp) P.delay_pos
  · intro h; obtain ⟨π,_,_,_,_,_,hp,_,ht,_⟩ := P.stable_stationary h; exact ⟨π,hp,ht⟩

theorem unique (π ν : Measure (Population s)) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (hp : P.unitKernel.Invariant π) (hn : P.unitKernel.Invariant ν) : π=ν := by
  let : IsMarkovKernel P.unitKernel := inferInstanceAs (IsMarkovKernel (Uniformization.mix P.events.kernel _))
  exact invariant_unique_of_meet _ π ν hp hn (fun i j => ⟨_,P.drain i,P.drain j⟩)

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool
