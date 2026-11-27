import LeanQueueingTheory.Queue.FiniteOccupation
import LeanQueueingTheory.Probability.ExponentialMoments

/-! # Offered and blocked arrivals during a finite-buffer departure cycle -/
namespace LeanQueueingTheory.Queue.FiniteMG1
open MeasureTheory ProbabilityTheory Matrix Markov Probability.Randomization
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} (r : ℝ≥0) (B : Measure ℝ≥0) [IsProbabilityMeasure B]
  (hm : Integrable (fun t : ℝ≥0 => (t:ℝ)) B)

def attempts (n a : ℕ) := (if n=0 then 1 else 0)+a

/-- Arrivals during service that found every waiting place occupied. -/
def refused (k n a : ℕ) := (n-1+a)-k

theorem cycle_count (n : Level k) (a : ℕ) :
    n.val+attempts n a=1+(next k n a).val+refused k n a := by
  dsimp [attempts,next,refused]; split <;> omega

noncomputable def perCycle (p : Level k → ℝ) (f : Level k → ℕ → ℝ) :=
  ∑ n,p n*∫ a,f n a ∂arrivals r ∘ₘ B

include hm in
theorem offered_mean (p : Level k → ℝ) (hn : ∑ i,p i=1) :
    perCycle r B p (fun n a => (attempts n a:ℝ))=p 0+(r:ℝ)*∫ t : ℝ≥0,(t:ℝ) ∂B := by
  have eq (n : Level k) : (∫ a,(attempts n a:ℝ) ∂arrivals r ∘ₘ B)=
      (if n=0 then 1 else 0)+(r:ℝ)*∫ t : ℝ≥0,(t:ℝ) ∂B := by
    by_cases h : n=0
    · subst n; simp only [attempts,Fin.val_zero,if_pos,Nat.cast_add,Nat.cast_one]
      rw [integral_add (integrable_const _) (integrable_service_count B r hm),integral_const,probReal_univ,
        one_smul,service_count_mean B r hm]
    · have ne : n.val≠0 := fun e => h (Fin.ext e)
      simp [attempts,ne,h,service_count_mean B r hm]
  simp only [perCycle,eq,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hn,one_mul,mul_ite,mul_zero,
    mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem next_mean (p : Level k → ℝ)
    (inv : p ᵥ* embedded k r (serviceLaw B hm)=p) :
    perCycle r B p (fun n a => ((next k n a).val:ℝ))=∑ n,p n*(n.val:ℝ) := by
  have val (n : Level k) : (∫ a,((next k n a).val:ℝ) ∂arrivals r ∘ₘ B)=
      ∑ j : Level k, embedded k r (serviceLaw B hm) n j*(j.val:ℝ) := by
    simp only [embedded_eq]
    let law := transition k B r n
    have eq : (∫ j : Level k,(j.val:ℝ) ∂law)=∫ a,((next k n a).val:ℝ) ∂arrivals r ∘ₘ B :=
      integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [←eq,integral_fintype .of_finite]; rfl
  simp only [perCycle,val,Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [←mul_assoc,←Finset.sum_mul,show ∀ j,∑ i,p i*embedded k r (serviceLaw B hm) i j=p j from congrFun inv]

private theorem next_integrable (n : Level k) :
    Integrable (fun a => ((next k n a).val:ℝ)) (arrivals r ∘ₘ B) := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable k
  exact ae_of_all _ fun a => by rw [Real.norm_natCast]; exact_mod_cast Nat.le_of_lt_succ (next k n a).isLt

theorem refused_mean (p : Level k → ℝ) (hn : ∑ i,p i=1)
    (inv : p ᵥ* embedded k r (serviceLaw B hm)=p) :
    perCycle r B p (fun n a => (refused k n a:ℝ))=p 0+(r:ℝ)*(∫ t : ℝ≥0,(t:ℝ) ∂B)-1 := by
  have count (n : Level k) (a : ℕ) : (refused k n a:ℝ)=
      ((n.val:ℝ)+(attempts n a:ℝ))-(1+((next k n a).val:ℝ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (cycle_count n a)
    push_cast at h; linarith
  have att (n : Level k) : Integrable (fun a => (attempts n a:ℝ)) (arrivals r ∘ₘ B) := by
    unfold attempts; push_cast; exact (integrable_const _).add (integrable_service_count B r hm)
  let μ := arrivals r ∘ₘ B
  have each (n : Level k) : (∫ a,(refused k n a:ℝ) ∂μ)=
      ((n.val:ℝ)+∫ a,(attempts n a:ℝ) ∂μ)-(1+∫ a,((next k n a).val:ℝ) ∂μ) := by
    simp_rw [count]
    have hi : Integrable (fun a => (n.val:ℝ)+(attempts n a:ℝ)) μ := (integrable_const _).add (att n)
    have hj : Integrable (fun a => (1:ℝ)+((next k n a).val:ℝ)) μ := (integrable_const _).add (next_integrable r B n)
    rw [integral_sub hi hj,integral_add (integrable_const _) (att n), integral_add (integrable_const _) (next_integrable r B n)]
    simp [μ]
  have net := next_mean r B hm p inv
  have offered := offered_mean r B hm p hn
  change (∑ n,p n*∫ a,(refused k n a:ℝ) ∂μ)=_
  simp only [each,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_one,hn]
  change ((∑ n,p n*(n.val:ℝ))+perCycle r B p (fun n a => (attempts n a:ℝ)))-
    (1+perCycle r B p (fun n a => ((next k n a).val:ℝ)))=_
  rw [net,offered]
  ring

theorem positive_cycle (p : Level k → ℝ) (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1)
    (inv : p ᵥ* embedded k r (serviceLaw B hm)=p) (hr : 0<r) : 0<cycleTime r (serviceLaw B hm) p := by
  have nn : 0≤perCycle r B p (fun n a => (refused k n a:ℝ)) :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (hp n) (integral_nonneg (fun a => Nat.cast_nonneg _)))
  rw [refused_mean r B hm p hn inv] at nn
  have mean : (∫ t,t ∂(serviceLaw B hm).law)=∫ t : ℝ≥0,(t:ℝ) ∂B :=
    integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)
  have pos : 0<(r:ℝ)*cycleTime r (serviceLaw B hm) p := by
    rw [cycleTime,mean,mul_add,mul_div_cancel₀ _ (NNReal.coe_pos.mpr hr).ne']; linarith
  exact pos_of_mul_pos_right pos r.coe_nonneg

/-- The fraction of lost offers is exactly the full-buffer calendar
probability. The mean cycle accounts for the exponential idle wait when empty. -/
theorem loss_fraction (p : Level k → ℝ) (hn : ∑ i,p i=1)
    (inv : p ᵥ* embedded k r (serviceLaw B hm)=p) (hr : 0<r) (pos : 0<cycleTime r (serviceLaw B hm) p) :
    perCycle r B p (fun n a => (refused k n a:ℝ))/perCycle r B p (fun n a => (attempts n a:ℝ))=
      calendar r (serviceLaw B hm) p (Fin.last (k+1)) := by
  have mean : (∫ t,t ∂(serviceLaw B hm).law)=∫ t : ℝ≥0,(t:ℝ) ∂B :=
    integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)
  rw [refused_mean r B hm p hn inv,offered_mean r B hm p hn,(blocking_calendar r _ p hn inv hr pos).1,mean]
  have h : 0<p 0+(r:ℝ)*(∫ t : ℝ≥0,(t:ℝ) ∂B) := by
    have hp := mul_pos (NNReal.coe_pos.mpr hr) pos
    dsimp only [cycleTime] at hp; rw [mean,mul_add,mul_div_cancel₀ _ (NNReal.coe_pos.mpr hr).ne'] at hp; exact hp
  rw [add_comm ((r:ℝ)*_)]; field_simp [h.ne']

end LeanQueueingTheory.Queue.FiniteMG1
