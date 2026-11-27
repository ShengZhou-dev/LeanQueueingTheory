import LeanQueueingTheory.Queue.DiffusionReentry
import LeanQueueingTheory.Probability.ExponentialMoments

/-! # Continuous and discretized queue length in the diffusion approximation -/
namespace LeanQueueingTheory.Queue.Approximation.Reentry
open MeasureTheory Set Real
open scoped ENNReal NNReal
noncomputable section
private def momentKernel (g x : ℝ) : ℝ := x * exp (-(g*x))

private theorem kernel_integrable {g : ℝ} (hg : 0 < g) :
    IntegrableOn (momentKernel g) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1:ℝ)) (by norm_num) (p := 1) one_pos hg
  unfold momentKernel
  simpa only [Real.rpow_one,neg_mul] using h

private theorem tail_kernel {g : ℝ} (hg : 0 < g) :
    (∫ x in Ioi 1, momentKernel g x) = (g+1)*exp (-g)/g^2 := by
  let F := fun x : ℝ => -(x/g+1/g^2)*exp (-g*x)
  have der (x : ℝ) : HasDerivAt F (momentKernel g x) x := by
    convert! (((((hasDerivAt_id x).div_const g).add_const (1/g^2)).neg).mul
      (((hasDerivAt_id x).const_mul (-g)).exp)) using 1
    dsimp [momentKernel]; rw [neg_mul]; field_simp; ring
  have all := LeanQueueingTheory.Probability.Exponential.integral_eq hg id
  have mean := LeanQueueingTheory.Probability.Exponential.mean hg
  change (∫ x : ℝ, x ∂ProbabilityTheory.expMeasure g) = g*(∫ x in Ioi 0, momentKernel g x) at all
  rw [mean,← Ioc_union_Ioi_eq_Ioi (a := (0:ℝ)) (b := 1) zero_le_one,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi ((kernel_integrable hg).mono_set (fun _ h => h.1))
    ((kernel_integrable hg).mono_set (Ioi_subset_Ioi zero_le_one)),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (by
      apply Continuous.intervalIntegrable; unfold momentKernel; fun_prop)] at all
  simp only [F,zero_div,mul_zero,exp_zero,mul_one,neg_add_rev] at all
  field_simp at all ⊢
  linear_combination -all

/-- The continuous first moment differs from the ceiling-bin mean by half
the probability of a busy server. -/
theorem continuous_mean {g r : ℝ} (hg : 0 < g) :
    (∫ x in Ioi 0, x*density r g x) = r*(1/2+1/g) := by
  let K := momentKernel g
  let V := volume.restrict (Ioc (0:ℝ) 1)
  have kl := (kernel_integrable hg).mono_set (fun _ h => h.1 : Ioc (0:ℝ) 1 ⊆ Ioi 0)
  have ku := (kernel_integrable hg).mono_set (Ioi_subset_Ioi (zero_le_one' ℝ))
  have linear : Integrable (fun x : ℝ => x) V := continuous_id.integrableOn_Ioc
  have l (x : ℝ) (hx : x ∈ Ioc 0 1) : x*density r g x = r*(x-K x) := by
    change 0 < x ∧ x ≤ 1 at hx
    simp [density,not_le.mpr hx.1,hx.2,lower,K,momentKernel]; ring
  have u (x : ℝ) (hx : x ∈ Ioi 1) : x*density r g x = (r*(exp g-1))*K x := by
    change 1 < x at hx
    simp [density,not_le.mpr hx,not_le.mpr (zero_lt_one.trans hx),upper,K,momentKernel]; ring
  have il : IntegrableOn (fun x => r*(x-K x)) (Ioc 0 1) volume := (linear.sub kl).const_mul r
  have iu : IntegrableOn (fun x => (r*(exp g-1))*K x) (Ioi 1) volume := ku.const_mul _
  have lin : (∫ x in Ioc (0:ℝ) 1, x) = 1/2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,integral_id]; norm_num
  have all := LeanQueueingTheory.Probability.Exponential.integral_eq hg id
  change (∫ x : ℝ, x ∂ProbabilityTheory.expMeasure g) = g*(∫ x in Ioi 0, K x) at all
  rw [LeanQueueingTheory.Probability.Exponential.mean hg,← Ioc_union_Ioi_eq_Ioi (a := (0:ℝ)) (b := 1) zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi kl ku,tail_kernel hg] at all
  rw [← Ioc_union_Ioi_eq_Ioi (a := (0:ℝ)) (b := 1) zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (il.congr_fun (fun x hx => (l x hx).symm) measurableSet_Ioc)
      (iu.congr_fun (fun x hx => (u x hx).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc l,setIntegral_congr_fun measurableSet_Ioi u,
    integral_const_mul,integral_sub linear kl,lin,integral_const_mul,tail_kernel hg]
  have cancel : exp g * exp (-g) = 1 := by rw [← Real.exp_add,add_neg_cancel,exp_zero]
  field_simp at all ⊢
  dsimp [K,V] at *
  linear_combination 2*r*all + 2*r*(g+1)*cancel

/-- With the textbook variance-rate correction, Little's formula for the
number waiting yields the Kingman waiting-time approximation (8.1.12). -/
theorem kingman_wait {a h ca cb : ℝ} (ha : 0 < a) (hh : 0 < h) (load : a*h < 1)
    (_spread : 0 < ca+cb) :
    let r := a*h
    let g := 2*(h⁻¹-a)/(a*(ca+cb))
    (r*(1+1/g)-r)/a = r*h*(ca+cb)/(2*(1-r)) := by
  dsimp only
  have hm : h⁻¹-a ≠ 0 := (sub_pos.mpr (by rw [← one_div,lt_div_iff₀ hh]; exact load)).ne'
  field_simp
  ring

end
end LeanQueueingTheory.Queue.Approximation.Reentry
