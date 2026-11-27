import LeanQueueingTheory.Network.FeedbackCompletions
import LeanQueueingTheory.ContinuousTime.PoissonRouting

/-! # The stationary completion process with feedback has non-Poisson void probabilities -/
namespace LeanQueueingTheory.Network.FeedbackCompletions
open MeasureTheory ProbabilityTheory Set Filter Markov ContinuousTime Probability
open scoped ENNReal NNReal

private theorem prod_real {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν] {F : Set (A × B)} (h : MeasurableSet F) :
    (μ.prod ν).real F=∫ x,ν.real (Prod.mk x ⁻¹' F) ∂μ := by
  rw [measureReal_def,Measure.prod_apply h,← integral_toReal (measurable_measure_prodMk_left h).aemeasurable (.of_forall (fun _ => measure_lt_top _ _))]
  rfl

private def tally (n : ℕ) (z : ℕ × (ℕ → Fin 5)) := count n z.1 z.2

@[fun_prop] private theorem measurable_tally (n : ℕ) : Measurable (tally n) :=
  measurable_from_prod_countable_right (fun k => measurable_snd.comp (MarkedChain.measurable_after step n (k,0)))

theorem stationary_void_steps (n : ℕ) : initialLaw.real (tally n ⁻¹' {0})=
    (2/3:ℝ)*(4/5:ℝ)^n+(1/3:ℝ)*(1/5:ℝ)^n := by
  let F : Set ℕ := {0}
  let a := (4*(4/5:ℝ)^n-(1/5:ℝ)^n)/3
  let b := (1/5:ℝ)^n
  have zero : π.real F=1/2 := by rw [MM1.distribution_real_singleton]; norm_num [MM1.mass,MM1.Rates.rho,populationRates]
  have one : π.real Fᶜ=1-1/2 := by
    rw [measureReal_compl (show MeasurableSet F from measurableSet_singleton _),zero]; simp
  rw [prod_real π marks ((measurable_tally n) (measurableSet_singleton _))]
  change (∫ k,emptyWindow n k ∂π)=_
  have cases' : emptyWindow n=F.piecewise (fun _ => a) (fun _ => b) := by
    funext k; cases k with
    | zero => simpa [F,a] using (void_steps n).2
    | succ k => simpa [F,b] using (void_steps n).1 k
  rw [cases',integral_piecewise (show MeasurableSet F from measurableSet_singleton _) (integrableOn_const (measure_ne_top π F)) (integrableOn_const (measure_ne_top π Fᶜ)),
    setIntegral_const,setIntegral_const,zero,one]; dsimp [a,b]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : CountPath Ω) (hN : IsPoissonProcess N 5 P)

def completions (t : ℝ≥0) (z : Ω × (ℕ × (ℕ → Fin 5))) := tally (N t z.1) z.2

include hN
theorem void_probability (t : ℝ≥0) : (P.prod initialLaw).real (completions N t ⁻¹' {0})=
    (2/3:ℝ)*Real.exp (-(t:ℝ))+(1/3:ℝ)*Real.exp (-4*(t:ℝ)) := by
  have hm : Measurable (completions N t) :=
    (measurable_from_prod_countable_right (f := fun z : ℕ × (ℕ × (ℕ → Fin 5)) => tally z.1 z.2) measurable_tally).comp
      (((hN.measurable t).comp measurable_fst).prodMk measurable_snd)
  rw [prod_real P initialLaw (hm (measurableSet_singleton _))]
  let F (n : ℕ) := initialLaw.real (tally n ⁻¹' {0})
  change (∫ ω,(F ∘ N t) ω ∂P)=_
  rw [(hN.count_law t).integral_comp (f := F) Measurable.of_discrete.aestronglyMeasurable]
  have hi (v : ℝ) (hv : v ∈ Icc 0 1) : Integrable (fun n : ℕ => v^n) (poissonMeasure (5*t)) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall (fun n => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hv.1 n)]; exact pow_le_one₀ hv.1 hv.2))
  change (∫ n,F n ∂poissonMeasure (5*t))=_
  simp only [F,stationary_void_steps]; rw [integral_add ((hi _ (by norm_num)).const_mul _) ((hi _ (by norm_num)).const_mul _),
    integral_const_mul,integral_const_mul,Randomization.poisson_pgf,Randomization.poisson_pgf]
  push_cast; congr 3 <;> ring

theorem not_poisson (r : ℝ≥0) : ¬IsPoissonProcess (completions N) r (P.prod initialLaw) := by
  intro h
  have same (t : ℝ≥0) : (2/3:ℝ)*Real.exp (-(t:ℝ))+(1/3:ℝ)*Real.exp (-4*(t:ℝ))=Real.exp (-(r*t:ℝ)) := by
    exact (void_probability N hN t).symm.trans (((h.count_law t).measureReal_eq (measurableSet_singleton 0)).trans (Poisson.no_arrivals r t))
  have a := same 1
  have b := same 2
  norm_num at a b
  have twice (x : ℝ) : Real.exp (x*2)=Real.exp x ^ 2 := by rw [mul_two,Real.exp_add,pow_two]
  have one := twice (-1)
  have four := twice (-4)
  norm_num at one four
  rw [show -(↑r*2:ℝ)=(-↑r)*2 by ring,twice] at b
  rw [one,four,← a] at b
  have ne : Real.exp (-4:ℝ)≠Real.exp (-1:ℝ) := Real.exp_injective.ne (by norm_num)
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

end LeanQueueingTheory.Network.FeedbackCompletions
