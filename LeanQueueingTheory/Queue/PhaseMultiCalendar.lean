import LeanQueueingTheory.Queue.PhaseMultiPopulation

/-! # Explicit invariant PH/M/s rows at every level, including the finite boundary -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Matrix Markov Markov.PhaseType PhaseClock MeasureTheory ProbabilityTheory Set
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (T : Representation I)
  (s : ℕ) (r : ℝ≥0) (z : ℝ)

noncomputable def weights (n : ℕ) : I → ℝ :=
  let v:=tailPhase T ((s:ℝ≥0)*r) z
  if n<s then backwardFrom T s (departures s r) v (s-n) else z^(n-s) • v

theorem tail_weights (n : ℕ) (h : s≤n) :
    weights T s r z n=z^(n-s) • tailPhase T ((s:ℝ≥0)*r) z := if_neg (not_lt.mpr h)

theorem at_or_below (n : ℕ) (h : n≤s) : weights T s r z n=
    backwardFrom T s (departures s r) (tailPhase T ((s:ℝ≥0)*r) z) (s-n) := by
  rcases h.lt_or_eq with lt|rfl
  · exact if_pos lt
  · simp [weights,backwardFrom]

theorem recurrence (hz : z<1) (fix : transform T ((s:ℝ≥0)*r) z=z) (n : ℕ) :
    weights T s r z n ᵥ* MPH1.A T (departures s r n)=(departures s r (n+1):ℝ) • weights T s r z (n+1) := by
  by_cases below:n<s
  · rw [at_or_below T s r z n below.le,at_or_below T s r z (n+1) below,backwards_step T s _ _ n below,smul_vecMul,vecMul_vecMul,
      nonsing_inv_mul _ ((MPH1.A T _).isUnit_iff_isUnit_det.mp (MPH1.A_unit_all T _)),vecMul_one]
  · have le:=le_of_not_gt below
    rw [tail_weights T s r z _ le,tail_weights T s r z _ (by omega),saturated s r _ le,saturated s r _ (by omega),
      smul_vecMul,tail_equation T _ hz fix,smul_smul,smul_smul,show n+1-s=n-s+1 by omega,pow_succ]
    congr 1; ring

theorem weights_nonneg (hz : 0≤z) (n : ℕ) (i : I) : 0≤weights T s r z n i := by
  let v:=tailPhase T ((s:ℝ≥0)*r) z
  have nv (j : I) : 0≤v j:=Finset.sum_nonneg fun k _ => mul_nonneg (T.initial k).coe_nonneg (T.resolvent_nonneg _ k j)
  have nn (k : ℕ) (j : I) : 0≤backwardFrom T s (departures s r) v k j := by
    induction k generalizing j with
    | zero => exact nv j
    | succ k ih =>
      exact mul_nonneg (departures s r _).coe_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (MPH1.A_inverse_nonneg T _ l j))
  unfold weights; split
  · exact nn _ _
  · exact mul_nonneg (pow_nonneg hz _) (nv i)

noncomputable def normalizer := (∑ n ∈ Finset.range s,∑ i,weights T s r z n i)+
  (1-z)⁻¹*(∑ i,tailPhase T ((s:ℝ≥0)*r) z i)

theorem total_weights (hz : z∈Ioo 0 1) :
    HasSum (fun n : ℕ => ∑ i,weights T s r z n i) (normalizer T s r z) := by
  apply (hasSum_nat_add_iff' s).mp
  have h:=(hasSum_geometric_of_lt_one hz.1.le hz.2).mul_right (∑ i,tailPhase T ((s:ℝ≥0)*r) z i)
  simp only [normalizer,add_sub_cancel_left]
  apply h.congr_fun; intro n
  simp only [tail_weights T s r z (n+s) (Nat.le_add_left _ _),Nat.add_sub_cancel,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem first_factor (hs : 0<s) (hz : z<1) (fix : transform T ((s:ℝ≥0)*r) z=z) :
    weights T s r z (s-1) ᵥ* candidate T ((s:ℝ≥0)*r) z=weights T s r z s := by
  let g:=(s:ℝ≥0)*r
  let v:=tailPhase T g z
  have atS : weights T s r z s=v := by simp [weights,v,g]
  have flux:=congrArg (· ⬝ᵥ MPH1.ones) (recurrence T s r z hz fix (s-1))
  rw [←dotProduct_mulVec,MPH1.A_one,show s-1+1=s by omega,smul_dotProduct,smul_eq_mul,saturated s r s le_rfl,atS] at flux
  obtain ⟨i,hi⟩:=exit_positive T
  have one:=congrFun (row_sums T g hz fix) i
  change (g:ℝ)*(∑ k,(T.exitRate i*v k)*1)=T.exitRate i at one
  simp only [mul_one,←Finset.mul_sum] at one
  have scaled : (g:ℝ)*(v ⬝ᵥ MPH1.ones)=1 := by
    simp only [MPH1.ones,dotProduct,mul_one]; apply mul_left_cancel₀ hi.ne'; linarith only [one]
  change weights T s r z (s-1) ᵥ* vecMulVec T.exitRate v=_
  rw [vecMul_vecMulVec,flux,scaled,one_smul,atS]

/-- The finite boundary row annihilates the boundary operator in (7.5.37). -/
theorem corrected_boundary (hs : 0<s) (hz : z<1) (fix : transform T ((s:ℝ≥0)*r) z=z) :
    weights T s r z (s-1) ᵥ* (MPH1.A T (departures s r (s-1)) -
      (((s:ℝ≥0)*r:ℝ≥0):ℝ) • candidate T ((s:ℝ≥0)*r) z)=0 := by
  rw [vecMul_sub,recurrence T s r z hz fix (s-1),show s-1+1=s by omega,saturated s r s le_rfl,
    vecMul_smul,first_factor T s r z hs hz fix,sub_self]

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem infinite_calendar (load : frequency T<(s:ℝ≥0)*r) :
    let C:=population T s r
    ∃ z : ℝ,z∈Ioo 0 1 ∧ transform T ((s:ℝ≥0)*r) z=z ∧
      ∃ π : Measure (ℕ×I),IsProbabilityMeasure π ∧ (∀ t,(Uniformization.transition C.clock.kernel C.speed t).Invariant π) ∧
        ∀ n i,π.real {(n,i)}=(normalizer T s r z)⁻¹*weights T s r z n i := by
  obtain ⟨u,⟨hu,root⟩,_⟩:=unique_root T ((s:ℝ≥0)*r) load
  let w:=weights T s r u
  let v:=tailPhase T ((s:ℝ≥0)*r) u
  have nn:=weights_nonneg T s r u hu.1.le
  have top : ∀ i,0≤v i:=fun i => by simpa [weights,v] using nn s i
  have good : 0<∑ i,v i := by
    by_contra! low
    have f:=Finset.sum_eq_zero_iff_of_nonneg (fun i _ => top i) |>.mp (le_antisymm low (Finset.sum_nonneg (fun i _ => top i)))
    have zero : v=0:=funext fun i => f i (Finset.mem_univ _)
    have val : v ⬝ᵥ T.exitRate=u:=(dotProduct_mulVec ..).symm.trans root
    rw [zero,zero_dotProduct] at val; exact hu.1.ne val
  have pos : 0<normalizer T s r u := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun i _ => nn n i) (mul_pos (inv_pos.mpr (sub_pos.mpr hu.2)) good)
  exact ⟨u,hu,root,(population T s r).normalized w nn pos (total_weights T s r u hu)
    (balance T s r w (recurrence T s r u hu.2 root))⟩

end LeanQueueingTheory.Queue.PhaseMulti
