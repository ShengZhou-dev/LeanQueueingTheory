import LeanQueueingTheory.Queue.PriorityClearance
import LeanQueueingTheory.Queue.PriorityWorkloadPath
import LeanQueueingTheory.Queue.Priority

/-! # Waiting until the work eligible to precede a tagged arrival clears -/
namespace LeanQueueingTheory.Queue.Priority
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- At zero overtaking rate the initial work drains without interruption.
Otherwise the actual clock is stopped when the remaining eligible work first
reaches zero. Its successive gaps and marks obey the countdown recursion. -/
def Tagged (P : Measure Ω) (H W : Measure ℝ≥0) (ρ : ℝ) : Prop :=
  (ρ=0 ∧ W=H) ∨ ∃ (r : ℝ) (B : Measure ℝ≥0) (_ : IsProbabilityMeasure B)
    (T : Countdown.Trace P B r), 0<r ∧ Integrable (fun x : ℝ≥0 => (x:ℝ)) B ∧
    r*moment B=ρ ∧ HasLaw (T.left 0) H P ∧
    HasLaw T.elapsed (W.map ((↑) : ℝ≥0 → ℝ≥0∞)) P ∧ (∀ᵐ w ∂P,∑' n,(T.gap n w:ℝ≥0∞)=⊤)

theorem massMean_finite {U : Measure ℝ≥0} (h : Integrable (fun x : ℝ≥0 => (x:ℝ)) U) :
    massMean U≠⊤ := by
  have eq:=ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => x.coe_nonneg)
  simpa only [massMean,ENNReal.ofReal_coe_nnreal] using eq.symm.trans_ne ENNReal.ofReal_ne_top

theorem integrable_of_massMean {U : Measure ℝ≥0} (h : massMean U≠⊤) :
    Integrable (fun x : ℝ≥0 => (x:ℝ)) U := by
  refine ⟨by fun_prop,?_⟩
  simpa only [massMean,hasFiniteIntegral_iff_enorm,Real.enorm_eq_ofReal_abs,abs_of_nonneg NNReal.zero_le_coe,
    ENNReal.ofReal_coe_nnreal] using h.lt_top

theorem massMean_seen {P : Measure Ω} {X : Ω → ℝ≥0∞} {U : Measure ℝ≥0}
    (law : HasLaw X (U.map ((↑) : ℝ≥0 → ℝ≥0∞)) P) :
    (∫⁻ w,X w ∂P)=massMean U := by
  have e:=law.lintegral_comp (f := id) measurable_id.aemeasurable
  rwa [lintegral_map measurable_id (by fun_prop : Measurable ((↑) : ℝ≥0 → ℝ≥0∞))] at e

theorem Tagged.mean {P : Measure Ω} {H W : Measure ℝ≥0} {ρ : ℝ} (tag : Tagged P H W ρ)
    (stable : ρ<1) (hi : Integrable (fun x : ℝ≥0 => (x:ℝ)) H) :
    Integrable (fun x : ℝ≥0 => (x:ℝ)) W ∧ moment W=moment H/(1-ρ) := by
  obtain ⟨rfl,rfl⟩|⟨r,B,prob,T,hr,hB,load,init,finish,proper⟩:=tag
  · simpa using hi
  · let :=prob
    have start : T.work 0=massMean H := init.lintegral_comp (f := ((↑) : ℝ≥0 → ℝ≥0∞)) (by fun_prop)
    have e:=(T.clearing_mean hr hB (load ▸ stable) (start.trans_ne (massMean_finite hi)) proper).2
    rw [massMean_seen finish,start,massMean_real,load] at e
    refine ⟨integrable_of_massMean (e.trans_ne ENNReal.ofReal_ne_top),?_⟩
    have hn : 0≤moment H/(1-ρ) := div_nonneg (integral_nonneg fun x => x.coe_nonneg) (sub_pos.mpr stable).le
    simpa only [massMean_real,ENNReal.toReal_ofReal hn] using congrArg ENNReal.toReal e

namespace Records
variable {P : Measure Ω} (C : Records P ℕ)

theorem eligible_integrable {n k : ℕ} (le : k≤n) {U V : Measure ℝ≥0}
    (seen : HasLaw (C.ahead (Finset.range n) (Finset.range k)) (U.map ((↑) : ℝ≥0 → ℝ≥0∞)) P)
    (total : HasLaw (C.ahead (Finset.range n) (Finset.range n)) (V.map ((↑) : ℝ≥0 → ℝ≥0∞)) P)
    (finite : Integrable (fun x : ℝ≥0 => (x:ℝ)) V) : Integrable (fun x : ℝ≥0 => (x:ℝ)) U := by
  apply integrable_of_massMean
  have dom (w : Ω) : C.ahead (Finset.range n) (Finset.range k) w ≤ C.ahead (Finset.range n) (Finset.range n) w :=
    add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le) (fun _ _ _ => zero_le)) _
  exact ((massMean_seen seen ▸ massMean_seen total ▸ lintegral_mono dom).trans_lt (massMean_finite finite).lt_top).ne

/-- FCFS within each strict priority level. At a tagged arrival the work
ahead includes all service in progress and all waiting work at least as
urgent. Only strictly higher classes can subsequently overtake. -/
theorem strict_wait {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ} (U : ℕ → Measure ℝ≥0) (tagLaw : ℕ → Measure Ξ)
    (seen : ∀ k<N,HasLaw (C.ahead (Finset.range N) (Finset.range (k+1))) ((U k).map ((↑) : ℝ≥0 → ℝ≥0∞)) P)
    (finite : ∀ k<N,Integrable (fun x : ℝ≥0 => (x:ℝ)) (U k))
    (tag : ∀ k<N,Tagged (tagLaw k) (U k) (C.wait k) (load C.intensity k))
    (stable : ∀ k≤N,load C.intensity k<1) (k : ℕ) (hk : k<N) :
    moment (C.wait k)=C.residual (Finset.range N)/((1-load C.intensity k)*(1-load C.intensity (k+1))) := by
  apply class_wait (N := N) _ stable k hk
  intro i hi
  have eq:=((tag i hi).mean (stable i hi.le) (finite i hi)).2
  have e:=(eq_div_iff (sub_pos.mpr (stable i hi.le)).ne').mp eq
  rw [C.ahead_real _ _ _ (seen i hi) (finite i hi)] at e
  linarith

end Records
end LeanQueueingTheory.Queue.Priority
