import LeanQueueingTheory.Markov.DrivenPath
import LeanQueueingTheory.Markov.PhaseRenewal
import LeanQueueingTheory.Markov.FiniteExponentialKernel
import LeanQueueingTheory.Markov.UniformizedGenerator
import LeanQueueingTheory.Queue.BatchSizeSeries

/-! # The unbounded BMAP count and phase process of §7.2

The zero matrix index records silent motion; strictly positive batch sizes
also permit a return to the same phase. A finite uniformizing clock controls
the number of batches even when their sizes have unbounded support.
-/
namespace LeanQueueingTheory.Markov
open MeasureTheory ProbabilityTheory Matrix Set PhaseType
open scoped NNReal ENNReal

structure BatchMarkov (I : Type*) [Fintype I] where
  silent : Matrix I I ℝ
  batch : ℕ → Matrix I I ℝ
  off : ∀ i j, i≠j → 0≤silent i j
  nonneg : ∀ k i j, 0≤batch k i j
  summable : ∀ i j, Summable (fun k => batch k i j)
  balanced : ∀ i, (∑ j, silent i j) + ∑ j, ∑' k, batch k i j = 0

namespace BatchMarkov
variable {I : Type*} [Fintype I] [DecidableEq I] (B : BatchMarkov I)

noncomputable def speed : ℝ≥0 := ⟨clock B.silent,(clock_pos _).le⟩
omit [DecidableEq I] in
theorem speed_pos : 0<B.speed := clock_pos _

noncomputable def weight (i j : I) : ℕ → ℝ
  | 0 => killed B.silent i j
  | k+1 => (B.speed:ℝ)⁻¹*B.batch k i j

theorem weight_nonneg (i j : I) (b : ℕ) : 0 ≤ B.weight i j b := by
  cases b with
  | zero => exact killed_nonneg B.silent B.off i j
  | succ k => exact mul_nonneg (inv_nonneg.mpr B.speed.coe_nonneg) (B.nonneg k i j)

theorem sum_weight (i j : I) : HasSum (B.weight i j)
    (killed B.silent i j + (B.speed:ℝ)⁻¹ * ∑' k, B.batch k i j) := by
  rw [←hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,weight,add_sub_cancel_left]
  exact (B.summable i j).hasSum.mul_left _

theorem normalized (i : I) : ∑ j, ∑' b, B.weight i j b = 1 := by
  simp_rw [(B.sum_weight i _).tsum_eq]
  simp only [killed,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    Matrix.one_apply,Finset.sum_ite_eq,Finset.mem_univ,if_true,←Finset.mul_sum]
  change 1+(clock B.silent)⁻¹*(∑ j,B.silent i j)+(clock B.silent)⁻¹*(∑ j, ∑' k, B.batch k i j)=1
  rw [add_assoc,←mul_add,B.balanced,mul_zero,add_zero]

noncomputable def mark (i : I) : PMF (I × ℕ) :=
  ⟨fun x => ENNReal.ofReal (B.weight i x.1 x.2),by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [ENNReal.tsum_prod',tsum_fintype]
    simp_rw [←ENNReal.ofReal_tsum_of_nonneg (B.weight_nonneg i _) (B.sum_weight i _).summable]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => tsum_nonneg (B.weight_nonneg i j)),B.normalized,ENNReal.ofReal_one]⟩

/-- A PH renewal process is the unit-batch specialization with rank-one restart. -/
noncomputable def ofPH (R : PhaseType.Representation I) : BatchMarkov I where
  silent := R.generator
  batch k i j := if k=0 then R.restart i j else 0
  off := R.off_diag
  nonneg k i j := by
    by_cases h : k=0 <;> simp [h,PhaseType.Representation.restart,mul_nonneg (R.exitRate_nonneg i) (R.initial j).coe_nonneg]
  summable i j := by
    apply summable_of_ne_finset_zero (s := {0}); intro k hk; simp_all
  balanced i := by simp [R.restart_total,PhaseType.Representation.exitRate]

noncomputable def capped (K : ℕ) := Queue.BatchAdmission.Input.fromSeries K B.silent B.batch B.off B.nonneg B.summable B.balanced

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem mark_mass (i j : I) (b : ℕ) : (B.mark i).toMeasure.real {(j,b)} = B.weight i j b := by
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (B.weight_nonneg i j b)

abbrev State (I : Type*) := ℕ × I

def advance (x : State I) (u : I × ℕ) : State I := (x.1+u.2,u.1)

noncomputable def kernel : Kernel (State I) (State I) where
  toFun x := ((B.mark x.2).map (advance x)).toMeasure
  measurable' := Measurable.of_discrete
instance : IsMarkovKernel B.kernel :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (((B.mark x.2).map (advance x)).toMeasure))⟩

theorem row_mass (n : ℕ) (i j : I) (b : ℕ) : (B.kernel (n,i)).real {(n+b,j)} = B.weight i j b := by
  have pre : advance (n,i) ⁻¹' {(n+b,j)} = {(j,b)} := by
    ext ⟨a,k⟩; simp [advance,and_comm]
  change (((B.mark i).map _).toMeasure).real _ = _
  rw [←PMF.toMeasure_map _ _ Measurable.of_discrete,measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),pre]
  exact B.mark_mass i j b

theorem jump_rate (n b : ℕ) (i j : I) :
    HasDerivWithinAt (fun t : ℝ => (Uniformization.transition B.kernel B.speed t.toNNReal (n,i)).real {(n+b,j)})
      (if b=0 then B.silent i j else B.batch (b-1) i j) (Ici 0) 0 := by
  have h := Uniformization.generator B.kernel B.speed (n,i) {(n+b,j)}
  rw [B.row_mass] at h
  convert! h using 1
  cases b with
  | zero =>
    change (if 0=0 then B.silent i j else _) = (clock B.silent) * (killed B.silent i j - (Measure.dirac (n,i)).real {(n+0,j)})
    by_cases e : i=j <;> simp [killed,e,measureReal_def,Measure.dirac_apply',(clock_pos B.silent).ne']
  | succ k =>
    simp [weight,measureReal_def,Measure.dirac_apply',
      B.speed_pos.ne']

theorem time_grid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} (h : ContinuousTime.IsPoissonProcess N B.speed P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (h0 : t 0=0) (i : I) (D : List (Set (State I))) :
    (P.prod (RandomMapChain.law B.kernel)) {z | ∀ j (hj : j<D.length),
      Uniformization.path N (0,i) (t (j+1)) z ∈ D[j]} = Uniformization.cylinderProbability B.kernel
        (fun j => Probability.Poisson.countLaw B.speed (t (j+1)-t j)) (0,i) D :=
  Uniformization.path_grid B.kernel h t ht h0 _ D

end BatchMarkov
end LeanQueueingTheory.Markov
