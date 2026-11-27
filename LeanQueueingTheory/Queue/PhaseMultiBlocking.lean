import LeanQueueingTheory.Queue.PhaseMultiFlow
import LeanQueueingTheory.Queue.StatisticalMultiplexer

/-! # Blocking probability of a PH offer in the finite multiserver queue -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Markov Markov.PhaseType PhaseClock MeasureTheory ProbabilityTheory Set StatisticalMultiplexer
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (T : Representation I) (N : ℕ) (g : ℝ≥0) (d : ℕ → ℝ≥0) (empty : d 0=0) (bound : ∀ n,d n≤g)

theorem blocking (π : Measure (ℕ×I)) [IsProbabilityMeasure π]
    (inv : (finitePopulation T N g d empty bound).clock.kernel.Invariant π) (c : ℝ)
    (atoms : ∀ i,π.real {(N,i)}=c*finiteWeight T N d N i) :
    (cond (π.prod volume) (offers (fun x => exit T x.2) univ)).real
      (Prod.fst ⁻¹' {x : ℕ×I | x.1=N})=c/frequency T := by
  let rate:=fun x : ℕ×I => exit T x.2
  let all:=offers rate univ
  have hm : MeasurableSet all:=offers_meas _ _
  have den : (π.prod volume) all=ENNReal.ofReal (frequency T) := by
    rw [←offered_intensity T N g d empty bound π inv,Measure.prod_apply hm,
      ofReal_integral_eq_lintegral_ofReal]
    · apply lintegral_congr; intro x
      have e : Prod.mk x ⁻¹' all=Ioc 0 (rate x:ℝ) := by ext u; simp [all,offers]
      simp [e,Real.volume_Ioc,rate,exit]; rfl
    · apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ j,‖T.exitRate j‖)
      exact ae_of_all _ fun x => Finset.single_le_sum (fun j _ => norm_nonneg (T.exitRate j)) (Finset.mem_univ x.2)
    · exact ae_of_all _ fun x => T.exitRate_nonneg _
  let parts := fun j : I => ({(N,j)}:Set (ℕ×I)) ×ˢ Ioc 0 (T.exitRate j)
  have eq : all ∩ Prod.fst ⁻¹' {x : ℕ×I | x.1=N}=⋃ j,parts j := by
    ext ⟨⟨m,i⟩,u⟩
    simp only [all,offers,rate,parts,mem_inter_iff,mem_ofPred_eq,mem_univ,true_and,mem_preimage,
      mem_iUnion,mem_prod,mem_singleton_iff,Prod.mk.injEq,mem_Ioc,exit]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨i,⟨rfl,rfl⟩,h⟩
    · rintro ⟨j,⟨rfl,rfl⟩,h⟩; exact ⟨h,rfl⟩
  have dis : Pairwise (fun i j => Disjoint (parts i) (parts j)) := by
    intro i j ne; exact (disjoint_singleton.mpr (fun h => ne (congrArg Prod.snd h))).set_prod_left _ _
  change ((cond (π.prod volume) all) _).toReal=_
  rw [cond_apply hm,den,eq,measure_iUnion dis (fun j => (measurableSet_singleton _).prod measurableSet_Ioc),tsum_fintype]
  simp only [parts,Measure.prod_prod,Real.volume_Ioc,sub_zero,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (show 0≤frequency T from (inv_pos.mpr (mean_pos T)).le),ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (T.exitRate_nonneg _)]
  change _*(∑ i,π.real {(N,i)}*T.exitRate i)=_
  rw [capacity_flux T N d π c atoms,div_eq_inv_mul]

end LeanQueueingTheory.Queue.PhaseMulti
