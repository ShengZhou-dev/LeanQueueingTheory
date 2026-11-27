import LeanQueueingTheory.Markov.CountableStationarity
import LeanQueueingTheory.Markov.BoundedBirthDeath

/-! # Product-form stationarity for regular birth–death rates without a common bound -/
namespace LeanQueueingTheory.BirthDeath.Rates
open Markov MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
variable (r : Rates)

private def point (i : ℕ) (b : ℝ) (j : ℕ) := if j=i then b else 0

private theorem point_sum (i : ℕ) (b : ℝ) : HasSum (point i b) b := by
  apply (hasSum_pi_single i b).congr_fun
  intro j; by_cases e : j=i <;> simp [point,e]

noncomputable def countable : CountableGenerator where
  Q i j := point (i+1) (r.birth i) j + point (i-1) (r.down i) j - point i (r.birth i+r.down i) j
  off i j ne := by simp [point,Ne.symm ne]; exact add_nonneg (ite_nonneg (r.birth_nonneg i) le_rfl) (ite_nonneg (r.down_nonneg i) le_rfl)
  row i := by
    simpa only [sub_self] using ((point_sum (i+1) (r.birth i)).add (point_sum (i-1) (r.down i))).sub
      (point_sum i (r.birth i+r.down i))

private theorem column (j : ℕ) :
    Summable (fun i => |r.countable.Q i j|) := by
  apply summable_of_ne_finset_zero (s := {j-1,j,j+1}); intro i hi
  have h1 : j≠i+1 := by intro e; apply hi; simp [e]
  have h2 : j≠i-1 := by intro e; apply hi; simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have h3 : j≠i := by intro e; apply hi; simp [e]
  simp [countable,point,h1,h2,h3]

private theorem q_balance (w : ℕ → ℝ) (d : DetailedBalance r.birth r.death w) (i j : ℕ) :
    w i*r.countable.Q i j=w j*r.countable.Q j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · by_cases e : j=i+1
    · subst j; simpa [countable,point,down,show i+1≠i-1 by omega,show i≠i+1+1 by omega] using d i
    · simp [countable,point,e,h.ne,h.ne',show i≠j+1 by omega,show i≠j-1 by omega,show j≠i-1 by omega]
  · rfl
  · by_cases e : i=j+1
    · subst i; simpa [countable,point,down,show j+1≠j-1 by omega,show j≠j+1+1 by omega] using (d j).symm
    · simp [countable,point,e,h.ne,h.ne',show j≠i+1 by omega,show j≠i-1 by omega,show i≠j-1 by omega]

theorem regular_reversible (reg : r.countable.Regular) (hs : Summable r.weight) (t : ℝ≥0) :
    (r.countable.transition t).IsReversible (r.pmf hs).toMeasure := by
  apply r.countable.reversible reg
  simp_rw [r.singleton_mass hs]
  exact r.q_balance _ r.mass_balance.detailedBalance

private theorem point_int (π : Measure ℕ) [IsProbabilityMeasure π] (i : ℕ) (a : ℝ) :
    Integrable (point i a) π ∧ ∫ j,point i a j ∂π = π.real {i}*a := by
  have eq : point i a=({i}:Set ℕ).indicator (fun _ => a) := by ext x; simp [point,indicator_apply]
  rw [eq]
  exact ⟨(integrable_const a).indicator (measurableSet_singleton i),by rw [integral_indicator (measurableSet_singleton _),setIntegral_const]; rfl⟩

theorem regular_balance (π : Measure ℕ) [IsProbabilityMeasure π]
    (inv : ∀ t : ℝ≥0,(r.countable.transition t).Invariant π) :
    GlobalBalance r.birth r.death (fun n => π.real {n}) := by
  have origin : (fun i => r.countable.Q i 0)=point 1 (r.death 1)-point 0 (r.birth 0) := by
    funext i; rcases i with _|i; · simp [countable,point,down]
    cases i <;> simp [countable,point,down]
  have interior (n : ℕ) : (fun i => r.countable.Q i (n+1))=point n (r.birth n)+
      point (n+2) (r.death (n+2))-point (n+1) (r.birth (n+1)+r.death (n+1)) := by
    funext i
    by_cases a : i=n <;> by_cases b : i=n+2 <;> by_cases c : i=n+1 <;>
      simp_all [countable,point,down,show n+1=i-1 ↔ i=n+2 by omega,eq_comm]; omega
  constructor
  · have h := r.countable.invariant_column π inv 0 (r.column 0)
    rw [origin,integral_sub' (point_int π _ _).1 (point_int π _ _).1,(point_int π _ _).2,(point_int π _ _).2] at h
    linarith
  · intro n
    have h := r.countable.invariant_column π inv (n+1) (r.column _)
    rw [interior,integral_sub' ((point_int π _ _).1.add (point_int π _ _).1) (point_int π _ _).1,
      integral_add' (point_int π _ _).1 (point_int π _ _).1,(point_int π _ _).2,(point_int π _ _).2,(point_int π _ _).2] at h
    linarith

private theorem atom_total (π : Measure ℕ) [IsProbabilityMeasure π] : HasSum (fun n : ℕ => π.real {n}) 1 := by
  have h := lintegral_countable' (μ := π) (f := fun _ : ℕ => (1:ℝ≥0∞))
  simp only [lintegral_const,measure_univ,mul_one,one_mul] at h
  have fin : (∑' n : ℕ, π {n})≠⊤ := by rw [←h]; simp
  have s := ENNReal.summable_toReal fin
  apply s.hasSum_iff.mpr
  simp only [←ENNReal.tsum_toReal_eq (fun _ => measure_ne_top π _),←h,ENNReal.toReal_one]

theorem regular_stationary_iff (reg : r.countable.Regular) :
    (∃ π : Measure ℕ, IsProbabilityMeasure π ∧ ∀ t : ℝ≥0,(r.countable.transition t).Invariant π)
      ↔ Summable r.weight := by
  constructor
  · rintro ⟨π,hπ,inv⟩
    exact r.summable_of_normalized (r.regular_balance π inv) (atom_total π)
  · intro hs; refine ⟨(r.pmf hs).toMeasure,inferInstance,fun t => ?_⟩
    let := r.countable.markov reg t; exact (r.regular_reversible reg hs t).invariant

theorem regular_unique (π : Measure ℕ) [IsProbabilityMeasure π] (inv : ∀ t : ℝ≥0,(r.countable.transition t).Invariant π) :
    (fun i => π.real {i})=r.mass :=
  r.unique_mass (r.regular_balance π inv) (atom_total π)

end LeanQueueingTheory.BirthDeath.Rates
