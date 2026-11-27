import LeanQueueingTheory.Queue.MixedElimination
import LeanQueueingTheory.Markov.OccupationLimit
import LeanQueueingTheory.Markov.ReturnOccupation

/-! # Regeneration, boundary probabilities and normalization of the mixed queue -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
variable {s : ℕ} (P : Pool s)

theorem positive_recurrent_iff :
    (∫⁻ w,RandomMapChain.returnTime ((0,0) : Population s) w ∂RandomMapChain.law P.events.kernel)<⊤ ↔
      P.delayArrival<s*P.delayService := by
  constructor
  · intro h; obtain ⟨π,hπ,hK⟩ := RandomMapChain.invariant_of_finite_return P.events.kernel _ h
    exact P.stationary_iff.mp ⟨π,hπ,fun t => Uniformization.invariant _ hK _⟩
  · intro h; obtain ⟨π,hπ,stat⟩ := P.stationary_iff.mpr h
    exact RandomMapChain.finite_mean_return _ π ((Uniformization.invariant_iff _ P.events.positive π).mp stat) _
      (P.empty_pos π (stat 1))

/-- All boundary masses in the elimination are computable as limits of finite-step
probabilities starting at the empty pool. This also covers zero rate in either arrival class. -/
theorem boundary_limit (π : Measure (Population s)) [IsProbabilityMeasure π] (inv : P.events.kernel.Invariant π)
    (i : Population s) : Tendsto (fun n => StationaryLimit.average
      (fun k j => ((P.events.kernel^k) (0,0)).real {j}) n i) atTop (𝓝 (π.real {i})) := by
  have hT : P.unitKernel.Invariant π := Uniformization.invariant _ inv _
  exact StationaryLimit.occupation_limit _ π inv (fun ν _ h => P.unique ν π (Uniformization.invariant _ h _) hT)
    _ (P.empty_pos π hT) i

private def openPool (x : Population s) : ℝ := if x.1+x.2.val<s then 1 else 0
private def idleCount (x : Population s) : ℝ := ((s-x.1-x.2.val:ℕ):ℝ)

private theorem phase_generator (x : Population s) : P.events.generator (fun y => (y.2.val:ℝ)) x=
    (P.lossArrival:ℝ)*openPool x-(x.2.val:ℝ)*P.lossService := by
  rw [P.generator]; simp only [sub_self,mul_zero,zero_add,add_zero,up,down,openPool]
  have death : (x.2.val:ℝ)*P.lossService*(((x.2.val-1:ℕ):ℝ)-(x.2.val:ℝ)) = -(x.2.val:ℝ)*P.lossService := by
    by_cases hz : x.2.val=0
    · simp [hz]
    · rw [Nat.cast_sub (by omega : 1≤x.2.val)]; push_cast; ring
  rw [death]; split_ifs with h
  · rw [min_eq_left (by omega)]; push_cast; ring
  · ring

/-- The finite normalization equation (4.3.10) follows by conserving both classes. -/
theorem normalization (π : Measure (Population s)) [IsProbabilityMeasure π] (inv : P.events.kernel.Invariant π) :
    ∑ x ∈ boundaryStates s,π.real {x}*((P.lossArrival:ℝ)/P.lossService + ((s-x.1-x.2.val:ℕ):ℝ)) =
      (s:ℝ)-(P.delayArrival:ℝ)/P.delayService := by
  let ph := fun x : Population s => (x.2.val:ℝ)
  have integ (g : Population s → ℝ) (b : ℝ) (hg : ∀ x, g x ∈ Icc 0 b) : Integrable g π :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable b (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hg x).1]; exact (hg x).2)
  have iph := integ ph s (fun x => ⟨Nat.cast_nonneg _,by change (x.2.val:ℝ)≤s; exact_mod_cast Nat.le_of_lt_succ x.2.isLt⟩)
  have ic := integ (openPool (s := s)) 1 (fun x => by unfold openPool; split <;> norm_num)
  have iid := integ (idleCount (s := s)) s (fun x => ⟨Nat.cast_nonneg _,by unfold idleCount; exact_mod_cast (Nat.sub_le ..).trans (Nat.sub_le ..)⟩)
  have iser := integ (serving (s := s)) s (fun x => ⟨Nat.cast_nonneg _,by unfold serving; exact_mod_cast (min_le_right x.1 (s-x.2.val)).trans (Nat.sub_le ..)⟩)
  have eq := P.events.invariant_test π inv ph iph
  simp only [ph,P.phase_generator] at eq
  rw [integral_sub (ic.const_mul _) (iph.mul_const _),integral_const_mul,integral_mul_const] at eq
  have count (x : Population s) : (serving x+ph x)+idleCount x=s := by
    have h : min x.1 (s-x.2.val)+x.2.val+(s-x.1-x.2.val)=s := by omega
    dsimp only [serving,ph,idleCount]; exact_mod_cast h
  have a := congrArg (fun f : Population s → ℝ => ∫ x,f x ∂π) (funext count)
  have isum : Integrable (fun x => serving x+ph x) π := iser.add iph
  rw [integral_add isum iid,integral_add iser iph,integral_const] at a
  let r := (P.lossArrival:ℝ)/P.lossService
  let f (x : Population s) := r*openPool x+idleCount x
  have h := (boundary_integral π f (fun x hx => by simp [f,openPool,not_lt.mpr hx,idleCount,show s-x.1-x.2.val=0 by omega])).2
  have same : ∑ x ∈ boundaryStates s,π.real {x}*(r+((s-x.1-x.2.val:ℕ):ℝ)) = ∑ x ∈ boundaryStates s,π.real {x}*f x := by
    apply Finset.sum_congr rfl; intro x hx
    have lt := (Finset.mem_filter.mp hx).2; simp [f,openPool,lt,idleCount]
  rw [same,←h]; dsimp only [f]; rw [integral_add (ic.const_mul _) iid,integral_const_mul]
  have hd := P.delay_flow π inv
  have hl : (P.lossService:ℝ)≠0 := (show (0:ℝ)<P.lossService from P.loss_pos).ne'
  have hu : (P.delayService:ℝ)≠0 := (show (0:ℝ)<P.delayService from P.delay_pos).ne'
  dsimp only [r,ph] at *; simp only [probReal_univ,one_smul] at a
  field_simp [hl,hu]; linear_combination (P.delayService:ℝ)*eq + ((P.delayService:ℝ)*P.lossService)*a + P.lossService*hd

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool
