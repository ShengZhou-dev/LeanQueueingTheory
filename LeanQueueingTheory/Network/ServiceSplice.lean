import LeanQueueingTheory.Network.ServiceOrder
import LeanQueueingTheory.Probability.ExponentialMoments

/-! # Joining deletion and admission at a common configuration of survivors -/
namespace LeanQueueingTheory.Network.ServiceBox.WorkLaw
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability.Exponential LeanQueueingTheory.ContinuousTime.Renewal

noncomputable def exponential : WorkLaw where
  law := expMeasure 1
  probability := isProbabilityMeasure_expMeasure zero_lt_one
  nonneg := by
    suffices pos : ∀ᵐ x ∂expMeasure 1, 0 < x from pos.mono fun _ h => h.le
    let := isProbabilityMeasure_expMeasure (show 0 < (1:ℝ) from one_pos)
    rw [ae_iff]
    simp only [not_lt]
    change expMeasure 1 (Iic 0) = 0
    rw [← ofReal_measureReal,← cdf_eq_real,cdf_expMeasure_eq zero_lt_one]
    norm_num
  integrable := by change Integrable (fun x : ℝ => x) _; simpa using integrable_power (rate := 1) zero_lt_one 1
  mean_one := by simpa using mean (rate := 1) zero_lt_one

theorem exponential_residual : exponential.residual = exponential.law := by
  let := isProbabilityMeasure_expMeasure (show 0 < (1:ℝ) from one_pos)
  change volume.withDensity (survivalDensity (expMeasure 1)) = volume.withDensity (exponentialPDF 1)
  congr 1
  ext x
  by_cases hx : 0 ≤ x
  · rw [survivalDensity,indicator_of_mem (show x ∈ Ici 0 from hx),← ofReal_measureReal,
      survival (rate := 1) zero_lt_one hx,exponentialPDF_of_nonneg hx,one_mul,one_mul]
  · simp [survivalDensity,hx,exponentialPDF_of_neg (lt_of_not_ge hx)]

end LeanQueueingTheory.Network.ServiceBox.WorkLaw

namespace LeanQueueingTheory.Network.ResidualNetwork
open MeasureTheory Set ServiceBox
variable {I : Type*} {A B : Cell} {j : Position A} {k : Position B}

private noncomputable def splicePick (a : I ↪ Position A) (b : I ↪ Position B) :
    Position B ↪ Position A ⊕ Position B := by
  classical
  let f := fun t : Position B => if h : ∃ i, b i = t then Sum.inl (a h.choose) else Sum.inr t
  refine ⟨f,fun u v h => ?_⟩
  dsimp only [f] at h
  split at h <;> rename_i hu <;> split at h <;> rename_i hv
  · exact hu.choose_spec.symm.trans ((congrArg b (a.injective (Sum.inl.inj h))).trans hv.choose_spec)
  · contradiction
  · contradiction
  · exact Sum.inr.inj h

/-- Positions indexed by I are the very same surviving jobs on both sides.
All other target positions receive independent fresh service draws. -/
noncomputable def Transfer.splice (a : I ↪ Position A) (b : I ↪ Position B)
    (keep : ∀ i, slotLaw A.work (some j) false (a i) = slotLaw B.work (some k) true (b i))
    (draw : ∀ t, t ∉ Set.range b → (B.work t).law = slotLaw B.work (some k) true t) :
    Transfer A B j k where
  pick := splicePick a b
  same t := by
    classical
    change Sum.elim _ _ (if h : ∃ i, b i = t then Sum.inl (a h.choose) else Sum.inr t) = _
    split <;> rename_i h
    · exact (keep h.choose).trans (congrArg (slotLaw B.work (some k) true) h.choose_spec)
    · exact draw t h

/-- The fallback branch for a clock of speed zero can refresh that one clock. -/
noncomputable def Transfer.refresh (A : Cell) (j : Position A) : Transfer A A j j where
  pick := ⟨fun i => if i=j then .inr i else .inl i,by
    intro i l eq
    dsimp only at eq
    split at eq <;> split at eq <;> simp_all⟩
  same i := by
    change Sum.elim _ _ (if i=j then Sum.inr i else Sum.inl i) = _
    by_cases h : i=j
    · subst i; simp [slotLaw]
    · simp [h,slotLaw,Ne.symm h]

end LeanQueueingTheory.Network.ResidualNetwork
