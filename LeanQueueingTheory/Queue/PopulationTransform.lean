import LeanQueueingTheory.Queue.FCFSHistory

/-! # The distributional identity for the FCFS snapshot queue length -/
namespace LeanQueueingTheory.Queue.GIGITail
open MeasureTheory ProbabilityTheory Set Filter Real
open LeanQueueingTheory.Probability.IidSequence
open scoped ENNReal NNReal Topology
noncomputable section
variable {V U : Measure ℝ≥0} [IsProbabilityMeasure V] [IsProbabilityMeasure U]
abbrev prefixLaw (V U : Measure ℝ≥0) (n : ℕ) := Measure.pi (fun _ : Fin n => V.prod U)
def span {n : ℕ} (v : Fin n → Mark) := ∑ i, gap (v i)
@[fun_prop] theorem measurable_span (n : ℕ) : Measurable (@span n) := by unfold span; fun_prop
def snapshot (A : Measure ℝ≥0) (V U : Measure ℝ≥0) [IsProbabilityMeasure V] [IsProbabilityMeasure U] :=
  (A.prod (histories V U)).map (fun z => population z.2 (z.1:ℝ))

private theorem joint_prefix (n : ℕ) : HasLaw (fun w : History => (fun i : Fin n => w i,suffix n w))
    ((prefixLaw V U n).prod (histories V U)) (histories V U) := by
  have hi := (iIndepFun_infinitePi (P := fun _ : ℕ => V.prod U) (X := fun _ => id) (by fun_prop)).precomp (g := fun i : Fin n => i.val) Fin.val_injective
  exact (prefix_indep_suffix (V.prod U) n).hasLaw_prod (hi.hasLaw_pi (fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => V.prod U) i.val).hasLaw)) (suffix_law _ n)

/-- The nth preceding customer survives exactly when its tagged completion
exceeds the current age plus the sum of the n intervening renewal gaps. -/
theorem snapshot_tail (A : Measure ℝ≥0) [IsProbabilityMeasure A] (n : ℕ) :
    snapshot A V U (Ici ((n+1:ℕ):ℝ≥0∞)) =
    ∫⁻ a, ∫⁻ v, histories V U (late ((a:ℝ)+span v)) ∂prefixLaw V U n ∂A := by
  let F := fun z : ℝ≥0 × History => population z.2 (z.1:ℝ)
  have mF : Measurable F := measurable_population.comp (measurable_snd.prodMk (measurable_coe_nnreal_real.comp measurable_fst))
  rw [snapshot,Measure.map_apply mF measurableSet_Ici,Measure.prod_apply (mF measurableSet_Ici)]
  apply lintegral_congr; intro a
  let E := {p : (Fin n → Mark) × History | p.2 ∈ late ((a:ℝ)+span p.1)}
  have me : MeasurableSet E := ((measurable_const.add ((measurable_span n).comp measurable_fst)).prodMk measurable_snd) measurable_late
  change _ = ∫⁻ v, histories V U (Prod.mk v ⁻¹' E) ∂prefixLaw V U n
  rw [←Measure.prod_apply me]
  apply Eq.trans _ ((joint_prefix (V := V) (U := U) n).measure_eq me)
  congr 1; ext w
  change ((n+1:ℕ):ℝ≥0∞) ≤ population w a ↔ suffix n w ∈ late ((a:ℝ)+span (fun i : Fin n => w i))
  rw [population_ge]; simp only [present,elapsed,span]
  rw [Fin.sum_univ_eq_sum_range (fun i => gap (w i))]

private theorem prefix_laplace {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫⁻ v, ENNReal.ofReal (exp (-t*span v)) ∂prefixLaw V U n) =
      ENNReal.ofReal ((mgf (fun z : ℝ≥0 => (z:ℝ)) U (-t))^n) := by
  let f := fun z : Mark => exp (-t*gap z)
  have hi : Integrable f (V.prod U) := (gap_exp (U := U) ht).comp_snd V
  have eq (v : Fin n → Mark) : exp (-t*span v) = ∏ i, f (v i) := by rw [span,Finset.mul_sum,Real.exp_sum]
  simp_rw [eq]
  rw [←ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (μ := fun _ : Fin n => V.prod U) (fun _ => hi))
    (ae_of_all _ (fun _ => Finset.prod_nonneg (fun _ _ => (exp_pos _).le))),integral_fintype_prod_eq_pow,Fintype.card_fin]
  have m : (∫ z, f z ∂V.prod U) = mgf (fun z : ℝ≥0 => (z:ℝ)) U (-t) :=
    (measurePreserving_snd (μ := V) (ν := U)).hasLaw.integral_comp (f := fun z => exp (-t*(z:ℝ))) (by fun_prop)
  rw [m]

theorem snapshot_laplace (A : Measure ℝ≥0) [IsProbabilityMeasure A] (c : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫⁻ a : ℝ≥0, ∫⁻ v, ENNReal.ofReal (exp (c-t*((a:ℝ)+span v))) ∂prefixLaw V U n ∂A) =
      ENNReal.ofReal (exp (c+clockCGF A (-t)+(n:ℝ)*clockCGF U (-t))) := by
  have factor (a : ℝ≥0) (v : Fin n → Mark) : ENNReal.ofReal (exp (c-t*((a:ℝ)+span v))) =
      ENNReal.ofReal (exp c) * ENNReal.ofReal (exp (-t*(a:ℝ))) * ENNReal.ofReal (exp (-t*span v)) := by
    rw [←ENNReal.ofReal_mul (exp_pos _).le,←ENNReal.ofReal_mul (mul_pos (exp_pos _) (exp_pos _)).le,←Real.exp_add,←Real.exp_add]
    congr 2; ring
  simp_rw [factor]
  have inner (a : ℝ≥0) : (∫⁻ v, ENNReal.ofReal (exp c)*ENNReal.ofReal (exp (-t*(a:ℝ)))*
      ENNReal.ofReal (exp (-t*span v)) ∂prefixLaw V U n) = ENNReal.ofReal (exp c)*ENNReal.ofReal (exp (-t*(a:ℝ)))*
      ENNReal.ofReal ((mgf (fun z : ℝ≥0 => (z:ℝ)) U (-t))^n) := by
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),prefix_laplace ht.le]
  simp_rw [inner]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←ofReal_integral_eq_lintegral_ofReal (gap_exp (U := A) ht.le) (ae_of_all _ (fun _ => (exp_pos _).le)),
    exp_add,exp_add,Real.exp_nat_mul,clockCGF,clockCGF,exp_cgf (gap_exp (U := A) ht.le),exp_cgf (gap_exp (U := U) ht.le),
    ←ENNReal.ofReal_mul (exp_pos _).le]
  exact (ENNReal.ofReal_mul (mul_nonneg (exp_pos c).le (mgf_nonneg (X := NNReal.toReal) (μ := A) (t := -t)))).symm

end
end LeanQueueingTheory.Queue.GIGITail
