import LeanQueueingTheory.Queue.MixedStability

/-! # Conditional generating functions for the mixed delay/loss chain (§4.3.2) -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
variable {s : ℕ} (P : Pool s)

/-- The textbook transform is a joint slice. Its value at one is the phase probability. -/
noncomputable def slice (j : ℕ) (z : ℝ) (x : Population s) := if x.2.val=j then z^x.1 else 0
noncomputable def pgf (π : Measure (Population s)) (j : ℕ) (z : ℝ) := ∫ x,slice j z x ∂π

noncomputable def diagonal (j : ℕ) (z : ℝ) :=
  (P.delayArrival:ℝ)*z*(1-z)+((s-j:ℕ):ℝ)*P.delayService*(z-1)+(j:ℝ)*P.lossService*z
noncomputable def next (j : ℕ) (z : ℝ) := (j+1:ℕ)*P.lossService*z
noncomputable def correction (j : ℕ) (z : ℝ) (x : Population s) :=
  (z-1)*P.delayService*((s-x.1-x.2.val:ℕ):ℝ)*slice j z x +
  (if x.1+x.2.val<s then (P.lossArrival:ℝ) else 0)*z*
    ((if x.2.val+1=j then z^x.1 else 0)-slice j z x)

private theorem slice_identity (j : ℕ) (z : ℝ) (x : Population s) :
    z*P.events.generator (slice j z) x = -P.diagonal j z*slice j z x +
      P.next j z*slice (j+1) z x + P.correction j z x := by
  obtain ⟨i,k⟩ := x
  let m := min i (s-k.val)
  have plus : slice j z (i+1,k) = z*slice j z (i,k) := by
    by_cases he : k.val=j <;> simp [slice,he,pow_succ,mul_comm]
  have lossIn : (if i+k.val<s then (P.lossArrival:ℝ) else 0)*slice j z (i,up k)=
      (if i+k.val<s then (P.lossArrival:ℝ) else 0)*(if k.val+1=j then z^i else 0) := by
    by_cases h : i+k.val<s
    · simp [slice,up,min_eq_left (by omega : k.val+1≤s),h]
    · simp [h]
  have lossOut : (k.val:ℝ)*slice j z (i,down k)=(j+1:ℕ)*slice (j+1) z (i,k) := by
    by_cases hz : k.val=0
    · simp [slice,hz]
    · by_cases he : k.val=j+1
      · simp [slice,down,he]
      · simp [slice,down,he,show k.val-1≠j by omega]
  have same : (k.val:ℝ)*slice j z (i,k)=(j:ℝ)*slice j z (i,k) := by
    by_cases he : k.val=j <;> simp [slice,he]
  have delayOut : z*(m:ℝ)*(slice j z (i-1,k))=(m:ℝ)*slice j z (i,k) := by
    cases i with
    | zero => simp [m]
    | succ i => by_cases he : k.val=j <;> simp [slice,he,pow_succ]; ring
  have idle : (m:ℝ)*slice j z (i,k)=((s-j:ℕ):ℝ)*slice j z (i,k)-((s-i-k.val:ℕ):ℝ)*slice j z (i,k) := by
    by_cases he : k.val=j
    · rw [←sub_mul]; congr 1
      have h : m+(s-i-k.val)=s-j := by dsimp [m]; omega
      exact eq_sub_of_add_eq (by exact_mod_cast h)
    · simp [slice,he]
  rw [P.generator,plus]; dsimp only [diagonal,next,correction]
  change z*(_ + _ + (m:ℝ)*P.delayService*_ + _)=_
  linear_combination z*(P.lossService:ℝ)*lossOut - z*(P.lossService:ℝ)*same +
    z*lossIn + (P.delayService:ℝ)*delayOut + (P.delayService:ℝ)*(1-z)*idle

private theorem slice_int (π : Measure (Population s)) [IsProbabilityMeasure π] (j : ℕ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    Integrable (slice j z) π := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall (fun x => ?_))
  by_cases h : x.2.val=j
  · simpa [slice,h,abs_of_nonneg hz.1] using pow_le_one₀ hz.1 hz.2 (n := x.1)
  · simp [slice,h]

/-- Only states with a free server contribute to the boundary polynomial. -/
theorem correction_support (j : ℕ) (z : ℝ) (x : Population s) (h : s≤x.1+x.2.val) :
    P.correction j z x=0 := by simp [correction,not_lt.mpr h,show s-x.1-x.2.val=0 by omega]

noncomputable def boundaryStates (s : ℕ) : Finset (Population s) :=
  ((Finset.range s) ×ˢ Finset.univ).filter fun x => x.1+x.2.val<s
noncomputable def boundary (π : Measure (Population s)) (j : ℕ) (z : ℝ) :=
  ∑ x ∈ boundaryStates s,π.real {x}*P.correction j z x

theorem boundary_integral (π : Measure (Population s)) [IsProbabilityMeasure π] (g : Population s → ℝ)
    (off : ∀ x,s≤x.1+x.2.val → g x=0) :
    Integrable g π ∧ ∫ x,g x ∂π=∑ i ∈ boundaryStates s,π.real {i}*g i := by
  classical
  let f (i : Population s) := ({i}:Set (Population s)).indicator (fun _ => g i)
  have eq : g=fun x => ∑ i ∈ boundaryStates s,f i x := by
    funext x
    by_cases h : x.1+x.2.val<s
    · have mem : x∈boundaryStates s := by simp [boundaryStates,h,show x.1<s by omega]
      simp [f,mem]
    · rw [off _ (not_lt.mp h)]
      simp [f,boundaryStates,h]
  have hi (i) : Integrable (f i) π := (integrable_const _).indicator (measurableSet_singleton i)
  rw [eq]; refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl; intro i _; rw [show (∫ x, f i x ∂π)=_ from integral_indicator_const _ (measurableSet_singleton i)]; rw [←eq]; rfl

/-- The triangular transform equations (4.3.7–8) hold even at zeros of the diagonal. -/
theorem pgf_equation (π : Measure (Population s)) [IsProbabilityMeasure π] (inv : P.events.kernel.Invariant π)
    (j : ℕ) {z : ℝ} (hz : z∈Icc 0 1) : P.diagonal j z*pgf π j z=P.next j z*pgf π (j+1) z+P.boundary π j z := by
  have hg := P.events.invariant_test π inv _ (slice_int π j hz)
  have h := congrArg (fun f : Population s → ℝ => ∫ x,f x ∂π) (funext (P.slice_identity j z))
  obtain ⟨hi,he⟩ := boundary_integral π _ (P.correction_support j z)
  have i1 := (slice_int π j hz).const_mul (-P.diagonal j z)
  have i2 := (slice_int π (j+1) hz).const_mul (P.next j z)
  have isum : Integrable (fun x => -P.diagonal j z*slice j z x +P.next j z*slice (j+1) z x) π := i1.add i2
  rw [integral_const_mul,hg,mul_zero,integral_add isum hi,integral_add i1 i2,integral_const_mul,integral_const_mul,he] at h
  unfold pgf boundary; linarith

theorem pgf_end (π : Measure (Population s)) (z : ℝ) : pgf π (s+1) z=0 := by
  simp [pgf,slice,show ∀ x : Population s,x.2.val≠s+1 from fun x => x.2.isLt.ne]

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool
