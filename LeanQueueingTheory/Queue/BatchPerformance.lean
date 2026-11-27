import LeanQueueingTheory.Queue.BatchPopulation

/-! # Population, delay and Little's identity in M[X]/G/1 -/
namespace LeanQueueingTheory.Queue.BatchWaiting
open MeasureTheory ProbabilityTheory Set StationaryWorkload BatchDurations VacationEmbedded
open scoped NNReal

variable (B O : Measure ℝ≥0) [IsProbabilityMeasure B] [IsProbabilityMeasure O]
    (P Q C : Measure ℕ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure C]
    {r d : ℝ≥0}

/-- Time and departure means, and the correct arrival rate in Little's law
for a typical customer (6.5.14, 6.5.26, 6.5.28). -/
theorem population_and_wait
    (flow : (edges P Q C r d).fst = (edges P Q C r d).snd) (hr : 0<r)
    (stat : output Q C (duringService B C r) = Q) (positive : ∀ᵐ b ∂C, b≠0)
    (ordinary : Stationary O (batchService B C) r)
    (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) (hm : 0<mean B)
    (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) B)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C) (hc₂ : Integrable (fun n : ℕ => (n:ℝ)^2) C)
    (hg : 0<sizeMean C) (stable : (r:ℝ)*(sizeMean C*mean B)<1) :
    let ρ := (r:ℝ)*sizeMean C*mean B
    let extra := (sizeSecond C-sizeMean C)/(2*sizeMean C)
    let base := ρ + ((r:ℝ)*sizeMean C)^2*second B/(2*(1-ρ))
    sizeMean P = base+ρ*extra/(1-ρ) ∧ sizeMean Q = sizeMean P+extra ∧
      sizeMean P = (r:ℝ)*sizeMean C*(mean (customerWait B C O)+mean B) := by
  intro ρ extra base
  have h := count_moments B C r hi h₂ hc hc₂
  have hρ : sizeMean (duringService B C r) = ρ := h.2.2.1.trans (by dsimp [ρ]; ring)
  have pos : 0<ρ := mul_pos (mul_pos (show 0<(r:ℝ) from hr) hg) hm
  have sb : ρ<1 := by dsimp [ρ]; rwa [mul_assoc]
  have tp := time_mean P Q C _ flow hr stat positive hc h.1 h.2.1 (hρ ▸ pos) (hρ ▸ sb)
  have dq := departure_mean P Q C flow hr tp.1 hc hg hc₂
  have w := customer_mean B C O ordinary (show 0≤(r:ℝ) from r.coe_nonneg) hi h₂ hc hc₂ hg stable
  have t := tp.2
  rw [h.2.2.2,hρ] at t
  refine ⟨?_,dq.2,?_⟩
  · rw [t]
    dsimp [base,extra]
    field_simp [(sub_pos.mpr sb).ne',hg.ne']
    dsimp [ρ]
    ring
  · rw [t,w.2,show (r:ℝ)*(sizeMean C*mean B)=ρ by dsimp [ρ];ring]
    field_simp [(sub_pos.mpr sb).ne',hg.ne']
    dsimp [ρ]
    ring

/-- In (6.5.23) the printed integrand contains an extra point mass
of the j-fold batch convolution with a free index n. For unit batches,
n=0 and z=1 that factor keeps only the empty Poisson interval. -/
theorem printed_service_pgf :
    let K := Probability.RandomCountSum.sums (Measure.dirac (1:ℕ))
    (∫ j, (K j).real {0} ∂poissonMeasure 1) = Real.exp (-1) ∧
    G (duringService (Measure.dirac 1) (Measure.dirac 1) 1) 1 = 1 ∧ Real.exp (-1)<1 := by
  intro K
  have e (j : ℕ) : K j = Measure.dirac j := by
    let M := Measure.pi (fun _ : Fin j => Measure.dirac (1:ℕ))
    have ones (i : Fin j) : ∀ᵐ x ∂M, x i=1 :=
      (measurePreserving_eval (fun _ : Fin j => Measure.dirac (1:ℕ)) i).quasiMeasurePreserving.ae (p := fun n => n=1) (by simp)
    have he : (fun w : Fin j → ℕ => ∑ i, w i) =ᵐ[M] (fun _ => j) :=
      (ae_all_iff.mpr ones).mono fun w hw => by simp [hw]
    change M.map _ = _
    rw [Measure.map_congr he]; simp
  have eq : (fun j => (K j).real {0}) = ({0}:Set ℕ).indicator (fun _ => (1:ℝ)) := by
    ext j; rw [e]; cases j <;> simp [measureReal_def]
  rw [eq,integral_indicator_const _ (measurableSet_singleton _),poissonMeasure_real_singleton]
  norm_num [G,Real.exp_lt_one_iff]

end LeanQueueingTheory.Queue.BatchWaiting
