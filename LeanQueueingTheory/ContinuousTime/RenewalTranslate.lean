import LeanQueueingTheory.ContinuousTime.RenewalHarmonic
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Limits of translated renewal rewards

Bounded uniformly continuous translates admit locally convergent
subsequences. A renewal equation with a vanishing input makes every such
limit harmonic. Nonarithmetic increments force the limit to be constant,
whose value is identified by averaging over the equilibrium first delay.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped MeasureTheory Topology ENNReal

/-- The gap law is not concentrated on the integer multiples of any span. -/
def Nonarithmetic (μ : Measure ℝ) : Prop :=
  ∀ a : ℝ, ¬ ∀ᵐ x ∂μ, x ∈ AddSubgroup.zmultiples a

theorem Nonarithmetic.dense {μ : Measure ℝ} (h : Nonarithmetic μ) :
    Dense (AddSubgroup.closure μ.support : Set ℝ) := by
  apply (AddSubgroup.dense_or_cyclic _).resolve_right
  rintro ⟨a,ha⟩
  apply h a
  filter_upwards [μ.support_mem_ae] with x hx
  rw [AddSubgroup.zmultiples_eq_closure, ← ha]
  exact AddSubgroup.subset_closure hx

/-- Subsequence compactness of the translates of one uniformly continuous
bounded real function. The limit is continuous on the entire real line. -/
theorem translate_subsequence {f : ℝ → ℝ} (hu : UniformContinuous f) {B : ℝ}
    (bound : ∀ x, |f x| ≤ B) (s : ℕ → ℝ) :
    ∃ (F : C(ℝ,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ x, Tendsto (fun n => f (s (φ n)+x)) atTop (𝓝 (F x)) := by
  let maps := fun n : ℕ => (⟨fun x => f (s n+x), hu.continuous.comp (continuous_const.add continuous_id)⟩ : C(ℝ,ℝ))
  let S := range maps
  have ec : UniformEquicontinuous (fun g : S => (g.val : ℝ → ℝ)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuous_iff.mp hu ε hε
    refine ⟨δ,hδ,?_⟩
    intro x y hxy g
    rcases g with ⟨_,n,rfl⟩
    exact H (by simpa using hxy : dist (s n+x) (s n+y) < δ)
  have compact : IsCompact (closure S) := by
    let : T2Space (UniformOnFun ℝ ℝ {K | IsCompact K}) := UniformOnFun.t2Space_of_covering
      (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := fun g : C(ℝ,ℝ) => (g : ℝ → ℝ))
      (𝔖 := {K | IsCompact K}) (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · exact fun K _ => ec.equicontinuous.equicontinuousOn K
    · intro K _ x _
      refine ⟨Icc (-B) B, isCompact_Icc, ?_⟩
      rintro _ ⟨n,rfl⟩
      exact abs_le.mp (bound _)
  obtain ⟨F,_,φ,hφ,H⟩ := compact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨F,φ,hφ,fun x => ((continuous_eval_const (F := C(ℝ,ℝ)) x).tendsto F).comp H⟩

theorem translated_integral {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (bound : ∀ x, |f x| ≤ B)
    {s : ℕ → ℝ} {F : ℝ → ℝ} (point : ∀ x, Tendsto (fun n => f (s n+x)) atTop (𝓝 (F x)))
    (P : Measure ℝ) [IsFiniteMeasure P] (x : ℝ) :
    Tendsto (fun n => ∫ y, f (s n+x-y) ∂P) atTop (𝓝 (∫ y, F (x-y) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun y => bound _) (ae_of_all _ fun y => ?_)
  simpa only [Function.comp_apply, Pi.sub_apply, id_eq, add_sub_assoc] using point (x-y)

/-- The abstract nonarithmetic renewal limit. Its two average identities are
verified for ordinary renewal rewards in the renewal theorem. -/
theorem nonarithmetic_reward_limit (μ R : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure R]
    (hn : Nonarithmetic μ) {f : ℝ → ℝ} (hu : UniformContinuous f) {B : ℝ}
    (bound : ∀ x, |f x| ≤ B)
    (equation : Tendsto (fun t => f t - ∫ y, f (t-y) ∂μ) atTop (𝓝 0))
    {L : ℝ} (average : Tendsto (fun t => ∫ y, f (t-y) ∂R) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨F,φ,hφ,point⟩ := translate_subsequence hu bound s
  let t := s ∘ φ
  have ht := hs.comp hφ.tendsto_atTop
  have P (x : ℝ) : Tendsto (fun n => f (t n+x)) atTop (𝓝 (F x)) := point x
  have harmonic (x : ℝ) : (∫ y, F (x-y) ∂μ) = F x := by
    have h := (P x).sub (translated_integral hu.continuous bound P μ x)
    have z := equation.comp (tendsto_atTop_add_const_right atTop x ht)
    exact (sub_eq_zero.mp (tendsto_nhds_unique h z)).symm
  have bF (x : ℝ) : |F x| ≤ B := le_of_tendsto (P x).abs (Eventually.of_forall fun n => bound _)
  have constant (x : ℝ) : F x = F 0 := by
    have mem : x ∈ (AddSubgroup.closure μ.support).topologicalClosure := by
      change x ∈ closure (AddSubgroup.closure μ.support : Set ℝ)
      rw [hn.dense.closure_eq]
      trivial
    simpa using (harmonic_periods μ F.continuous bF harmonic mem x).symm
  have limit := translated_integral hu.continuous bound P R 0
  simp_rw [constant] at limit
  simp only [add_zero, integral_const, probReal_univ, one_smul] at limit
  have e : F 0 = L := tendsto_nhds_unique limit (average.comp ht)
  exact ⟨φ, by simpa only [add_zero, e, t, Function.comp_apply] using P 0⟩

end LeanQueueingTheory.ContinuousTime.Renewal
