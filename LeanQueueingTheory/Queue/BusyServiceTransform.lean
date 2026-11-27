import LeanQueueingTheory.Queue.BusyServicePath

/-! # The Laplace transform of the first empty time from any initial population -/
namespace LeanQueueingTheory.Queue.BusyService
open MeasureTheory ProbabilityTheory Filter Set Probability.IidSequence
open scoped NNReal Topology

noncomputable def weight (s : ℝ≥0) (x : ℝ) (v : State) := Real.exp (-(s:ℝ)*v.2)*x^v.1

theorem weight_meas (s : ℝ≥0) (x : ℝ) : Measurable (weight s x) := by unfold weight; fun_prop

theorem weight_range (s : ℝ≥0) {x : ℝ} (hx : x∈Icc 0 1) (v : State) : weight s x v∈Icc 0 1 :=
  ⟨mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1 _),mul_le_one₀ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.coe_nonneg) v.2.coe_nonneg))
    (pow_nonneg hx.1 _) (pow_le_one₀ hx.1 hx.2)⟩

noncomputable def offspring (J : Measure Mark) (s : ℝ≥0) (x : ℝ) := ∫ a : Mark,weight s x a.swap ∂J

theorem fixed_point (J : Measure Mark) [IsProbabilityMeasure J] (s : ℝ≥0) :
    ∃ x ∈ Icc (0:ℝ) 1,offspring J s x=x := by
  have bound (x : ℝ) (hx : x∈Icc 0 1) (a : Mark) : ‖weight s x a.swap‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_range s hx _).1]; exact (weight_range s hx _).2
  have cont : ContinuousOn (offspring J s) (Icc 0 1) := continuousOn_of_dominated
    (fun x _ => ((weight_meas s x).comp measurable_swap).aestronglyMeasurable)
    (fun x hx => ae_of_all _ (bound x hx)) (integrable_const 1) (ae_of_all _ fun a => by unfold weight; fun_prop)
  have nn : 0≤offspring J s 0 := integral_nonneg fun _ => (weight_range s (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩) _).1
  have le : offspring J s 1≤1 := by
    apply (le_abs_self _).trans
    simpa [offspring,Real.norm_eq_abs] using (norm_integral_le_of_norm_le_const (ae_of_all J (bound 1 ⟨zero_le_one,le_rfl⟩)))
  obtain ⟨x,hx,h⟩:=intermediate_value_Icc (zero_le_one' ℝ) (continuousOn_id.sub cont)
    (show (0:ℝ)∈Icc (0-offspring J s 0) (1-offspring J s 1) from ⟨by linarith,by linarith⟩)
  exact ⟨x,hx,by change x-offspring J s x=0 at h; linarith⟩

variable (J : Measure Mark) [IsProbabilityMeasure J] (s : ℝ≥0) {x : ℝ} (hx : x∈Icc 0 1)

private theorem one_step (fix : offspring J s x=x) (v : State) :
    (∫ a,weight s x (step v a) ∂J)=weight s x v := by
  rcases v with ⟨i,t⟩
  cases i with
  | zero => simp [step]
  | succ i =>
    have eq (a : Mark) : weight s x (step (i+1,t) a)=(Real.exp (-(s:ℝ)*t)*x^i)*weight s x a.swap := by
      simp [weight,step,mul_add,Real.exp_add,pow_add]; ring
    simp_rw [eq]; rw [integral_const_mul,show (∫ a,weight s x a.swap ∂J)=x from fix]
    simp [weight,pow_succ,mul_assoc]

include hx in
theorem stopped_transform (fix : offspring J s x=x) (n : ℕ) (v : State) :
    (∫ w,weight s x (run n v w) ∂inputs J)=weight s x v := by
  induction n generalizing v with
  | zero => simp [run,Markov.MarkedChain.after]
  | succ n ih =>
    let f (z : Mark × Path) := weight s x (run n (step v z.1) z.2)
    have hstep : Measurable (step v) := by
      unfold step
      split_ifs
      · exact measurable_const
      · exact (measurable_const.add measurable_snd).prodMk (measurable_const.add measurable_fst)
    have hm : Measurable f := (weight_meas s x).comp ((measurable_run n).comp ((hstep.comp measurable_fst).prodMk measurable_snd))
    have hi : Integrable f (J.prod (inputs J)) := Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (weight_range s hx _).1]; exact (weight_range s hx _).2)
    have e := (head_tail_law J).integral_comp (f := f) hm.aestronglyMeasurable
    change (∫ w,f (w 0,suffix 1 w) ∂inputs J)=_
    change (∫ w,f (w 0,suffix 1 w) ∂inputs J)=∫ z,f z ∂J.prod (inputs J) at e
    rw [e,integral_prod _ hi]
    simp only [f,ih]; exact one_step J s fix v

noncomputable def transform (J : Measure Mark) (s : ℝ≥0) (i : ℕ) :=
  ∫ w,Real.exp (-(s:ℝ)*(duration i w:ℝ)) ∂inputs J

theorem busy_powers (hi : Integrable drift J) (neg : ∫ a,drift a ∂J < 0) :
    offspring J s (transform J s 1)=transform J s 1 ∧ ∀ i,transform J s i=(transform J s 1)^i := by
  obtain ⟨y,hy,fix⟩:=fixed_point J s
  have powers (i : ℕ) : transform J s i=y^i := by
    let f (n : ℕ) (w : Path) := weight s y (run n (i,0) w)
    have lim : ∀ᵐ w ∂inputs J,Tendsto (fun n => f n w) atTop (𝓝 (Real.exp (-(s:ℝ)*(duration i w:ℝ)))) := by
      filter_upwards [eventually_empty J hi neg i] with w ⟨m,hm⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with n hn
      simp [f,stays_empty m _ w hm n hn,weight,hm,duration_at_empty i m w hm]
    have ll := tendsto_integral_of_dominated_convergence (μ := inputs J) (F := f) (fun _ => (1:ℝ))
      (fun n => ((weight_meas s y).comp (run_at n _)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (weight_range s hy _).1]; exact (weight_range s hy _).2) lim
    have val (n : ℕ) : (∫ w,f n w ∂inputs J)=y^i := by
      rw [show (∫ w,f n w ∂inputs J)=weight s y (i,0) from stopped_transform J s hy fix n _]; simp [weight]
    simp only [val] at ll; exact (tendsto_nhds_unique ll tendsto_const_nhds)
  have one := powers 1; rw [pow_one] at one
  exact ⟨one ▸ fix,fun i => (powers i).trans (congrArg (fun z => z^i) one.symm)⟩

end LeanQueueingTheory.Queue.BusyService
