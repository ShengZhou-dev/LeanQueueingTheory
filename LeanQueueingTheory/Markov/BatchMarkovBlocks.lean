import LeanQueueingTheory.Markov.BatchMarkovTransform

/-! # Exact finite matrices for each joint count and terminal phase probability

An observation below a cutoff can only be reached through states below that
cutoff. The finite submatrix therefore gives the exact unbounded-process
probability at every elapsed time.
-/
namespace LeanQueueingTheory.Markov.BatchMarkov
open MeasureTheory ProbabilityTheory Matrix NormedSpace Set PhaseType
open scoped ENNReal NNReal Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (B : BatchMarkov I)

abbrev Strip (K : ℕ) (I : Type*) := Fin (K+1) × I
def embed {K : ℕ} (y : Strip K I) : State I := (y.1.val,y.2)

noncomputable def stripStep (K : ℕ) : Matrix (Strip K I) (Strip K I) ℝ :=
  fun x y => if x.1≤y.1 then B.weight x.2 y.2 (y.1.val-x.1.val) else 0

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem strip_nonneg (K : ℕ) (x y : Strip K I) : 0≤B.stripStep K x y :=
  ite_nonneg (B.weight_nonneg ..) le_rfl

theorem row_below (x y : State I) (h : y.1<x.1) : B.kernel x {y}=0 := by
  have empty : advance x ⁻¹' {y}=∅ := by
    ext u; change advance x u = y ↔ False
    exact ⟨fun e => by have eq := congrArg Prod.fst e; change x.1+u.2=y.1 at eq; omega,False.elim⟩
  change ((B.mark x.2).map (advance x)).toMeasure {y}=_
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (measurableSet_singleton _),empty,measure_empty]

theorem strip_row {K : ℕ} (x y : Strip K I) :
    B.kernel (embed x) {embed y} = ENNReal.ofReal (B.stripStep K x y) := by
  by_cases h : x.1≤y.1
  · rw [stripStep,if_pos h,←B.row_mass x.1.val x.2 y.2]
    simp [Nat.add_sub_of_le (show x.1.val≤y.1.val from h),embed]
  · simp [stripStep,h,B.row_below _ _ (show (embed y).1<(embed x).1 from lt_of_not_ge h)]

def extend {K : ℕ} (v : Strip K I → ℝ≥0∞) (x : State I) :=
  if h : x.1≤K then v (⟨x.1,by omega⟩,x.2) else 0

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem extend_sum {K : ℕ} (v : Strip K I → ℝ≥0∞) (x : State I) :
    extend v x = ∑ y, ({embed y} : Set (State I)).indicator (fun _ => v y) x := by
  classical
  by_cases h : x.1≤K
  · let y : Strip K I := (⟨x.1,by omega⟩,x.2)
    rw [Finset.sum_eq_single y]
    · simp [extend,h,y,embed]
    · intro z _ ne; apply (Set.indicator_of_notMem _ _)
      intro hz; apply ne; apply Prod.ext
      · exact Fin.ext (congrArg Prod.fst (show x=embed z from hz)).symm
      · exact (congrArg Prod.snd (show x=embed z from hz)).symm
    · simp
  · rw [extend,dif_neg h]
    symm; apply Finset.sum_eq_zero; intro y _
    apply Set.indicator_of_notMem
    intro hy
    have eq := congrArg Prod.fst (show x=embed y from hy)
    exact h (eq ▸ Nat.le_of_lt_succ y.1.isLt)

theorem extend_step {K : ℕ} (v : Strip K I → ℝ≥0∞) (x : State I) :
    (∫⁻ y, extend v y ∂B.kernel x) = extend (fun u => ∑ j, ENNReal.ofReal (B.stripStep K u j)*v j) x := by
  simp_rw [extend_sum v]
  rw [lintegral_finsetSum _ (fun j _ => (measurable_const.indicator (measurableSet_singleton _)))]
  simp_rw [lintegral_indicator_const (measurableSet_singleton _)]
  by_cases h : x.1≤K
  · let u : Strip K I := (⟨x.1,by omega⟩,x.2)
    rw [extend,dif_pos h]
    change (∑ j, v j * B.kernel (embed u) {embed j}) = _
    simp_rw [B.strip_row]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · rw [extend,dif_neg h]
    apply Finset.sum_eq_zero; intro j _
    rw [B.row_below _ _ (show (embed j).1<x.1 from lt_of_le_of_lt (Nat.le_of_lt_succ j.1.isLt) (lt_of_not_ge h)),mul_zero]

theorem strip_power {K : ℕ} (n : ℕ) (x : State I) (j : Strip K I) :
    (B.kernel^n) x {embed j} = extend (fun i => ENNReal.ofReal ((B.stripStep K ^n) i j)) x := by
  induction n generalizing x with
  | zero =>
    change Measure.dirac x {embed j} = _
    by_cases h : x.1≤K
    · let u : Strip K I := (⟨x.1,by omega⟩,x.2)
      have e : x=embed j ↔ u=j := by
        constructor
        · intro eq; exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (congrArg (fun x : State I => x.2) eq)
        · intro eq; exact congrArg embed eq
      rw [extend,dif_pos h]
      change _ = ENNReal.ofReal (((1 : Matrix (Strip K I) (Strip K I) ℝ)) u j)
      by_cases eq : u=j <;> simp [Measure.dirac_apply',Matrix.one_apply,e,eq]
    · have ne : x≠embed j := fun eq => h ((congrArg Prod.fst eq) ▸ Nat.le_of_lt_succ j.1.isLt)
      simp [extend,h,Measure.dirac_apply',ne]
  | succ n ih =>
    rw [pow_succ,pow_succ']
    change ((B.kernel^n) ∘ₖ B.kernel) x {embed j} = _
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton _)]
    simp_rw [ih]
    rw [B.extend_step]; congr 1; funext u
    rw [Matrix.mul_apply,ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (B.strip_nonneg ..)
      (Substochastic.power_nonneg _ (B.strip_nonneg K) n k j))]
    simp_rw [ENNReal.ofReal_mul (B.strip_nonneg K _ _)]

noncomputable def stripGenerator (K : ℕ) := (B.speed:ℝ) • (B.stripStep K-1)

theorem count_phase_probability {K : ℕ} (t : ℝ≥0) (x y : Strip K I) :
    (Uniformization.transition B.kernel B.speed t (embed x)).real {embed y} =
      exp ((t:ℝ) • B.stripGenerator K) x y := by
  let ν := Probability.Poisson.countLaw B.speed t
  change ((Measure.sum fun n => ν {n} • (B.kernel^n) (embed x)) {embed y}).toReal = _
  rw [Measure.sum_apply _ (measurableSet_singleton _),ENNReal.tsum_toReal_eq]
  · rw [stripGenerator,←(poisson_series (B.stripStep K) B.speed t x y).tsum_eq]
    apply tsum_congr; intro n
    rw [Measure.smul_apply,smul_eq_mul,B.strip_power n (embed x) y]
    have hx : (embed x).1≤K := Nat.le_of_lt_succ x.1.isLt
    rw [extend,dif_pos hx,ENNReal.toReal_mul]
    change _ * (ENNReal.ofReal ((B.stripStep K^n) x y)).toReal = _
    rw [ENNReal.toReal_ofReal (Substochastic.power_nonneg _ (B.strip_nonneg K) n x y)]
    rfl
  · intro n; let := Uniformization.pow_markov B.kernel n
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

end LeanQueueingTheory.Markov.BatchMarkov
