import LeanQueueingTheory.Queue.RenewalServerLaw

/-! # The probability and duration of a GI/M/s FCFS wait -/
namespace LeanQueueingTheory.Queue.RenewalServers
open MeasureTheory ProbabilityTheory Set Probability
open scoped ENNReal NNReal
variable {z : ℝ} (hz : z∈Ioo 0 1) (b : ℕ) (ν : Measure (Fin (b+1))) [IsProbabilityMeasure ν]

theorem tail (m : ℕ) : (fullLaw hz b ν).real (Ici (b+m))=ν.real {Fin.last b}*z^m := by
  let π:=fullLaw hz b ν
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (expand hz b ∘ₘ ν))
  have atom (n : ℕ) : π.real {b+n}=ν.real {Fin.last b}*((1-z)*z^n) := by
    simp only [π,measureReal_def,geometric_mass,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hz.1.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hz.2.le)]
  induction m with
  | zero =>
    have eq : clip b ⁻¹' {Fin.last b}=Ici b := by
      ext n; change clip b n=Fin.last b ↔ b≤n; rw [Fin.ext_iff]; change min b n=b ↔ _; omega
    have h:=congrArg (fun μ : Measure (Fin (b+1)) => μ.real {Fin.last b}) (projected hz b ν)
    simpa only [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),eq,Nat.add_zero,pow_zero,mul_one] using h
  | succ m ih =>
    have parts : Ici (b+m)=Ici (b+(m+1)) ∪ {b+m} := by ext n; simp; omega
    have dis : Disjoint (Ici (b+(m+1))) ({b+m}:Set ℕ) := disjoint_left.mpr (by rintro n h rfl; change b+(m+1)≤b+m at h; omega)
    change π.real (Ici (b+m))=_ at ih
    rw [parts,measureReal_union dis (measurableSet_singleton _),atom] at ih
    change π.real (Ici (b+(m+1)))=_
    rw [pow_succ]; linarith only [ih,show ν.real {Fin.last b}*((1-z)*z^m)=ν.real {Fin.last b}*z^m-ν.real {Fin.last b}*(z^m*z) by ring]

theorem wait_tail (g t : ℝ≥0) :
    ((poissonMeasure (g*t)).prod (fullLaw hz b ν)).real
      {u : ℕ × ℕ | b+1+u.1≤u.2}=ν.real {Fin.last b}*z*Real.exp (-((1-z)*g*t)) := by
  let π:=fullLaw hz b ν
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (expand hz b ∘ₘ ν))
  let μ:=poissonMeasure (g*t)
  let D: Set (ℕ × ℕ):={u | b+1+u.1≤u.2}
  change (μ.prod π).real D=_
  have fn (n : ℕ) : π.real (Ici (b+1+n))=ν.real {Fin.last b}*z*z^n := by
    rw [show b+1+n=b+(n+1) by omega]; change (fullLaw hz b ν).real _=_
    rw [tail,pow_succ]; ring
  have eq : (μ.prod π).real D=∫ n,π.real (Ici (b+1+n)) ∂μ := by
    rw [measureReal_def,Measure.prod_apply (.of_discrete : MeasurableSet D)]
    exact (integral_toReal (μ := μ) (f := fun n => π (Ici (b+1+n))) Measurable.of_discrete.aemeasurable
      (ae_of_all _ (fun _ => measure_lt_top _ _))).symm
  rw [eq]; simp only [fn,integral_const_mul,μ,Randomization.poisson_pgf,NNReal.coe_mul]
  congr 2; ring

end LeanQueueingTheory.Queue.RenewalServers
