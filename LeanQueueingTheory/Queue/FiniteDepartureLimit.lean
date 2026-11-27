import LeanQueueingTheory.Markov.CommonAtom
import LeanQueueingTheory.Queue.FiniteTruncation
import LeanQueueingTheory.Queue.VacationRestarts

/-! # All finite-buffer postdeparture initial populations converge to the same law -/
namespace LeanQueueingTheory.Queue.FiniteMG1
open MeasureTheory ProbabilityTheory Matrix Markov Probability.Randomization Set Filter
open scoped NNReal ENNReal Topology
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} (r : ℝ≥0) (B : Measure ℝ≥0) [IsProbabilityMeasure B]
  (hm : Integrable (fun s : ℝ≥0 => (s:ℝ)) B)

theorem zero_arrivals_pos : 0<(arrivals r ∘ₘ B).real {0} := by
  rw [VacationWorkload.zero_probability,StationaryWorkload.lst]
  have hi : Integrable (fun x : ℝ≥0 => Real.exp (-(r:ℝ)*(x:ℝ))) B := by
    apply Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.coe_nonneg) x.coe_nonneg))
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr
  simp [Function.support,Real.exp_ne_zero]

def drain (x : Level k) (m : ℕ) : Level k := ⟨x.val-m,by have h:=x.isLt; omega⟩

theorem no_offer_step (x : Level k) :
    (arrivals r ∘ₘ B).real {0}≤embedded k r (serviceLaw B hm) x (drain x 1) := by
  rw [embedded_eq]
  change _≤((arrivals r ∘ₘ B).map (next k x)).real {drain x 1}
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  apply singleton_subset_iff.mpr
  change next k x 0=drain x 1
  apply Fin.ext; dsimp [next,drain]; have h:=x.isLt; omega

theorem drain_block (m : ℕ) (x : Level k) :
    (arrivals r ∘ₘ B).real {0}^m ≤ (embedded k r (serviceLaw B hm)^m) x (drain x m) := by
  let M := embedded k r (serviceLaw B hm)
  have st (i : Level k) := (birth k r).terminal_stochastic (serviceLaw B hm) (start i)
  have nn (n : ℕ) := (FiniteInvariant.stochastic_pow M (fun i => (st i).1) (fun i => (st i).2) n).1
  induction m with
  | zero => simp [drain]
  | succ m ih =>
    have eq : drain x (m+1)=drain (drain x m) 1 := by apply Fin.ext; dsimp [drain]; omega
    rw [pow_succ,pow_succ,Matrix.mul_apply,eq]
    apply (mul_le_mul ih (no_offer_step r B hm _) measureReal_nonneg (nn _ _ _)).trans
    exact Finset.single_le_sum (fun l _ => mul_nonneg (nn m x l) ((st l).1 _)) (Finset.mem_univ _)

theorem departure_limit (p : Level k → ℝ) (mass : ∑ j,p j=1)
    (inv : p ᵥ* embedded k r (serviceLaw B hm)=p) (i j : Level k) :
    Tendsto (fun n : ℕ => (embedded k r (serviceLaw B hm)^n) i j) atTop (𝓝 (p j)) := by
  have st (x : Level k) := (birth k r).terminal_stochastic (serviceLaw B hm) (start x)
  apply FiniteInvariant.common_atom_limit (embedded k r (serviceLaw B hm)) (fun x => (st x).1) (fun x => (st x).2) (k+1) (Nat.succ_pos _)
    0 _ (pow_pos (zero_arrivals_pos r B) (k+1)) _ p mass inv i j
  intro x
  have eq : drain x (k+1)=0 := Fin.ext (by dsimp [drain]; have h:=x.isLt; omega)
  simpa only [eq] using drain_block r B hm (k+1) x

theorem departure_unique (p q : Level k → ℝ) (mp : ∑ j,p j=1) (mq : ∑ j,q j=1)
    (ip : p ᵥ* embedded k r (serviceLaw B hm)=p) (iq : q ᵥ* embedded k r (serviceLaw B hm)=q) : p=q :=
  funext (fun j => tendsto_nhds_unique (departure_limit r B hm p mp ip 0 j) (departure_limit r B hm q mq iq 0 j))

end LeanQueueingTheory.Queue.FiniteMG1
