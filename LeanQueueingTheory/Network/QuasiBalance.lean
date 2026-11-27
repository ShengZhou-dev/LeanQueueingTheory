import LeanQueueingTheory.Network.QuasiNode
import Mathlib.Probability.IdentDistrib

/-! # Conservation of marked customer flow and partial balance -/
namespace LeanQueueingTheory.Network.QuasiNode
open MeasureTheory ProbabilityTheory Set Filter Markov
open scoped Topology ENNReal NNReal
variable {E M : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [MeasurableSpace M]
variable (J : QuasiNode E M) (π : Measure E) [IsProbabilityMeasure π] (μ : Measure M) [IsProbabilityMeasure μ]
  (p q : unitInterval) (input : HasLaw J.input (bernoulliMeasure true false p) μ)
  (stat : HasLaw J.step π (π.prod μ)) (flux : J.Flux π μ q)

private noncomputable def hit {S : Type*} (A : Set S) := A.indicator (fun _ => (1:ℝ))
private theorem hit_int {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν] {A : Set S} (hA : MeasurableSet A) :
    Integrable (hit A) ν ∧ ∫ x,hit A x ∂ν=ν.real A := ⟨(integrable_const _).indicator hA,integral_indicator_one hA⟩

private def bit (b : Bool) : ℝ := (b.toNat:ℝ)
private theorem integral_bit {S : Type*} [MeasurableSpace S] (Q : Measure S) {f : S → Bool} {a : unitInterval}
    (h : HasLaw f (bernoulliMeasure true false a) Q) : ∫ x,bit (f x) ∂Q=(a:ℝ) := by
  change (∫ x,(bit ∘ f) x ∂Q)=_
  rw [h.integral_comp (f := bit) Measurable.of_discrete.aestronglyMeasurable]
  have e : bit=hit {true} := by funext b; cases b <;> simp [bit,hit]
  rw [e,(hit_int _ (measurableSet_singleton _)).2,measureReal_def,
    bernoulliMeasure_apply_of_mem_of_notMem a (measurableSet_singleton _) rfl (by decide)]
  rfl

include stat flux input
/-- In a lossless population model the output and input rates agree, including when the
stationary population has infinite mean. Each mark changes the population by at most one. -/
theorem rate_eq (size : E → ℕ) (conserve : ∀ z,size (J.step z)+(J.output z).toNat=size z.1+(J.input z.2).toNat) : p=q := by
  let Q := π.prod μ
  let pre := fun z : E × M => size z.1
  let post := fun z : E × M => size (J.step z)
  have law₁ : HasLaw Prod.fst π Q := measurePreserving_fst.hasLaw
  have eqLaw : IdentDistrib post pre Q Q := (stat.identDistrib law₁).comp Measurable.of_discrete
  let cut (n x : ℕ) := ((min x n:ℕ):ℝ)
  let F (n : ℕ) (z : E × M) := cut n (post z)-cut n (pre z)
  let Δ (z : E × M) := bit (J.input z.2)-bit (J.output z)
  have bound (n : ℕ) (z : E × M) : ‖F n z‖≤1 := by
    have cons : post z+(J.output z).toNat=pre z+(J.input z.2).toNat := conserve z
    have a : (J.input z.2).toNat≤1 := by cases J.input z.2 <;> decide
    have b : (J.output z).toNat≤1 := by cases J.output z <;> decide
    rw [Real.norm_eq_abs,abs_le]; dsimp [F,cut]
    have h1 : min (post z) n≤min (pre z) n+1 := by omega
    have h2 : min (pre z) n≤min (post z) n+1 := by omega
    exact ⟨by exact_mod_cast (show (-(1:ℤ))≤(min (post z) n:ℤ)-(min (pre z) n:ℤ) by omega),by exact_mod_cast (show (min (post z) n:ℤ)-(min (pre z) n:ℤ)≤1 by omega)⟩
  have hpre : Measurable pre := Measurable.of_discrete.comp measurable_fst
  have hpost : Measurable post := Measurable.of_discrete.comp J.step_meas
  have intcut (n : ℕ) (v : E × M → ℕ) (hv : Measurable v) : Integrable (cut n ∘ v) Q :=
    Integrable.of_bound (Measurable.of_discrete.comp hv).aestronglyMeasurable (n:ℝ) (.of_forall fun z => by
      change ‖((min (v z) n:ℕ):ℝ)‖≤n; rw [Real.norm_natCast]; exact_mod_cast min_le_right ..)
  have zero (n : ℕ) : ∫ z,F n z ∂Q=0 := by
    rw [show F n=fun z => (cut n ∘ post) z-(cut n ∘ pre) z from rfl,integral_sub (intcut _ _ hpost) (intcut _ _ hpre)]
    exact sub_eq_zero.mpr (eqLaw.comp (Measurable.of_discrete (f := cut n))).integral_eq
  have lim : Tendsto (fun n => ∫ z,F n z ∂Q) atTop (𝓝 (∫ z,Δ z ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => ((intcut _ _ hpost).sub (intcut n _ hpre)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall (bound n)) (.of_forall (fun z => ?_))
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop (max (pre z) (post z))] with n hn
    dsimp only [Δ,bit,F,cut,Pi.sub_apply,Function.comp_apply]; rw [min_eq_left ((le_max_right ..).trans hn),min_eq_left ((le_max_left ..).trans hn)]
    have hs : (post z:ℝ)+(J.output z).toNat=(pre z:ℝ)+(J.input z.2).toNat := by exact_mod_cast conserve z
    linarith
  simp_rw [zero] at lim
  have z := tendsto_nhds_unique lim tendsto_const_nhds
  have one := MarkedOutput.joint_of_flux Q π J.output J.step J.output_meas J.step_meas stat q flux
  have lin : HasLaw (fun z : E × M => J.input z.2) (bernoulliMeasure true false p) Q := input.comp measurePreserving_snd.hasLaw
  have lout : HasLaw J.output (bernoulliMeasure true false q) Q := measurePreserving_fst.hasLaw.fun_comp one
  have bi (f : E × M → Bool) (hf : Measurable f) : Integrable (fun z => bit (f z)) Q :=
    Integrable.of_bound ((Measurable.of_discrete (f := bit)).comp hf).aestronglyMeasurable 1 (.of_forall fun z => by cases f z <;> norm_num [bit])
  change (∫ z,bit (J.input z.2)-bit (J.output z) ∂Q)=0 at z
  rw [integral_sub (bi (fun z => J.input z.2) (J.input_meas.comp measurable_snd)) (bi _ J.output_meas),integral_bit Q lin,integral_bit Q lout] at z
  exact Subtype.ext (sub_eq_zero.mp z)

/-- Keeping the internal-transition term makes the statewise balance valid also for
nodes with internal service phases. All probabilities are per proposal; multiplying
both sides by the proposal rate gives rates per unit time. -/
theorem balance_with_internal (size : E → ℕ) (conserve : ∀ z,size (J.step z)+(J.output z).toNat=size z.1+(J.input z.2).toNat)
    (exclusive : ∀ z,J.input z.2=true → J.output z=false) (j : E) :
    let Q := π.prod μ
    Q.real {z | J.output z=true ∧ z.1=j}+Q.real {z | (J.input z.2=false ∧ J.output z=false) ∧ z.1=j} =
      Q.real {z | J.input z.2=true ∧ J.step z=j}+Q.real {z | (J.input z.2=false ∧ J.output z=false) ∧ J.step z=j} := by
  intro Q
  let A : Set (E × M) := {z | J.input z.2=true}
  let D : Set (E × M) := {z | J.output z=true}
  let H : Set (E × M) := {z | J.input z.2=false ∧ J.output z=false}
  have ma : MeasurableSet A := (J.input_meas.comp measurable_snd) (measurableSet_singleton true)
  have md : MeasurableSet D := J.output_meas (measurableSet_singleton true)
  have mh : MeasurableSet H := ((J.input_meas.comp measurable_snd) (measurableSet_singleton false)).inter (J.output_meas (measurableSet_singleton false))
  have split (f : E × M → E) (mf : Measurable f) : Q.real (f ⁻¹' {j})=
      Q.real (A ∩ f ⁻¹' {j})+Q.real (D ∩ f ⁻¹' {j})+Q.real (H ∩ f ⁻¹' {j}) := by
    let B := f ⁻¹' {j}; have mb := mf (measurableSet_singleton j)
    have dis : Disjoint (A ∩ B) (D ∩ B) := Set.disjoint_left.mpr (fun {z} h k => by have := exclusive z h.1; simp_all [D])
    have di : Disjoint ((A ∩ B) ∪ (D ∩ B)) (H ∩ B) := by
      apply Set.disjoint_left.mpr; intro z h k; obtain ⟨⟨a,b⟩,_⟩ := k
      rcases h with h|h; · exact Bool.noConfusion ((show J.input z.2=true from h.1).symm.trans a)
      exact Bool.noConfusion ((show J.output z=true from h.1).symm.trans b)
    have un : ((A ∩ B) ∪ (D ∩ B)) ∪ (H ∩ B)=B := by
      ext z; cases a : J.input z.2 <;> cases b : J.output z <;> simp [A,D,H,a,b]
    rw [←measureReal_union dis (md.inter mb),←measureReal_union di (mh.inter mb),un]
  have pre := split Prod.fst measurable_fst
  have post := split J.step J.step_meas
  have x : Q.real (Prod.fst ⁻¹' {j})=Q.real (J.step ⁻¹' {j}) :=
    (measurePreserving_fst.hasLaw.measureReal_eq (p := fun z : E => z=j) (measurableSet_singleton j)).trans (stat.measureReal_eq (measurableSet_singleton j)).symm
  have inc : Q.real (A ∩ Prod.fst ⁻¹' {j})=π.real {j}*(p:ℝ) := by
    have same : A ∩ Prod.fst ⁻¹' {j}=({j}:Set E) ×ˢ (J.input ⁻¹' {true}) := by ext z; exact and_comm
    rw [same,measureReal_prod_prod,show μ.real (J.input ⁻¹' {true})=(bernoulliMeasure true false p).real {true} from input.measureReal_eq (measurableSet_singleton true),measureReal_def (μ := bernoulliMeasure true false p),bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by decide)]; rfl
  have out : Q.real (D ∩ J.step ⁻¹' {j})=(q:ℝ)*π.real {j} := by
    change ((π.prod μ) {z | J.output z=true ∧ J.step z=j}).toReal=_
    rw [flux,ENNReal.toReal_mul]; rfl
  have rates := J.rate_eq π μ p q input stat flux size conserve
  rw [rates] at inc
  change Q.real (D ∩ Prod.fst ⁻¹' {j})+Q.real (H ∩ Prod.fst ⁻¹' {j})=Q.real (A ∩ J.step ⁻¹' {j})+Q.real (H ∩ J.step ⁻¹' {j})
  linarith only [pre,post,x,inc,out]

theorem partial_balance (size : E → ℕ) (conserve : ∀ z,size (J.step z)+(J.output z).toNat=size z.1+(J.input z.2).toNat)
    (exclusive : ∀ z,J.input z.2=true → J.output z=false) (j : E)
    (internal : (π.prod μ).real {z | (J.input z.2=false ∧ J.output z=false) ∧ z.1=j}=
      (π.prod μ).real {z | (J.input z.2=false ∧ J.output z=false) ∧ J.step z=j}) :
    (π.prod μ).real {z | J.output z=true ∧ z.1=j}=(π.prod μ).real {z | J.input z.2=true ∧ J.step z=j} := by
  have h := J.balance_with_internal π μ p q input stat flux size conserve exclusive j
  dsimp only at h; rw [internal] at h; exact add_right_cancel h

end LeanQueueingTheory.Network.QuasiNode
