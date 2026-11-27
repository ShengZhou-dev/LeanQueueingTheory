import LeanQueueingTheory.Queue.AdmissionStop

/-! # Standby exit is the infinite-horizon law of the stopped process -/
namespace LeanQueueingTheory.Queue.BatchAdmission.Input
open Matrix Markov Markov.PhaseType MeasureTheory NormedSpace Filter
open scoped Matrix.Norms.Operator Topology NNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ} (A : Input I K) (p : Policy)

theorem stopped_empty (t : ℝ) (a b : I) :
    exp (t • (A.stop p).G) (0,a) (0,b) = exp (t • A.jump p 0 0) a b := by
  have powers (n : ℕ) (i j : I) : ((A.stop p).G^n) (0,i) (0,j) = (A.jump p 0 0^n) i j := by
    induction n generalizing i j with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]
      simp [stop,Fin.succ_ne_zero,←ih,Matrix.mul_apply]
  have s := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) (t • (A.stop p).G)) (0,a)) (0,b)
  have u := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) (t • A.jump p 0 0)) a) b
  apply s.unique
  apply u.congr_fun; intro n; simp only [smul_pow,Matrix.smul_apply,smul_eq_mul,powers]

noncomputable def pointPeriod (t : ℝ≥0) : PeriodLaw where
  law := Measure.dirac (t:ℝ)
  probability := inferInstance
  supported := by simp
  finiteMean := integrable_dirac (by simp)

theorem stopped_limit_formula (proper : IsUnit (A.jump p 0 0)) (t : ℝ≥0) {n : Level K} (hn : n≠0) (a b : I) :
    exp ((t:ℝ) • (A.stop p).G) (0,a) (n,b) =
      ((1-exp ((t:ℝ) • A.jump p 0 0))*A.idleFirst p n) a b := by
  let D := pointPeriod t
  have terminal (j : Level K) (a b : I) : A.closeTerminal p D j a b = exp ((t:ℝ) • (A.stop p).G) (0,a) (j,b) := by
    rw [closeTerminal,ConservativeGenerator.terminal_entry]
    simp [D,pointPeriod]
  have empty : A.closeTerminal p D 0 = exp ((t:ℝ) • A.jump p 0 0) := by ext i j; rw [terminal,A.stopped_empty]
  have h := A.successful p D (θ := 0) le_rfl
  simp [ConservativeGenerator.durationTransform,empty] at h
  have eq : A.closeOccup p D 0 * (-(A.jump p 0 0)) = 1-exp ((t:ℝ) • A.jump p 0 0) := by rw [Matrix.mul_neg,h,neg_sub]
  have U : (-(A.jump p 0 0))*A.emptyPotential p=1 :=
    Matrix.mul_nonsing_inv _ ((-(A.jump p 0 0)).isUnit_iff_isUnit_det.mp proper.neg)
  rw [←terminal,A.interrupted p D hn,idleFirst,if_neg hn,←eq,←mul_assoc,Matrix.mul_assoc (A.closeOccup p D 0),U,mul_one]

theorem first_admission (proper : IsUnit (A.jump p 0 0)) {n : Level K} (hn : n≠0) (a b : I) :
    Tendsto (fun t : ℝ => exp (t • (A.stop p).G) (0,a) (n,b)) atTop (𝓝 (A.idleFirst p n a b)) := by
  let R := fromPhase (A.jump p 0 0) (fun i j ne => A.jump_nonneg p (fun h => ne (congrArg Prod.snd h)))
    (A.diagonal_row p 0) proper a
  have decay : Tendsto (fun t : ℝ => exp (t • A.jump p 0 0)) atTop (𝓝 0) := by
    have lim := (R.integrable_decay (s := 0) le_rfl 0).2
    change Tendsto (fun t : ℝ => t^0 • exp (t • shifted (A.jump p 0 0) 0)) atTop (𝓝 0) at lim
    simpa [shifted] using lim
  have limit : Tendsto (fun t : ℝ => (1-exp (t • A.jump p 0 0))*A.idleFirst p n) atTop (𝓝 (A.idleFirst p n)) := by
    simpa using ((tendsto_const_nhds (x := (1:Matrix I I ℝ))).sub decay).mul_const (A.idleFirst p n)
  apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp limit a) b).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (A.stopped_limit_formula p proper (⟨t,ht⟩:ℝ≥0) hn a b).symm

end LeanQueueingTheory.Queue.BatchAdmission.Input
