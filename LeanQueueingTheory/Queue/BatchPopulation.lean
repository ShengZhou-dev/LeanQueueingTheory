import LeanQueueingTheory.Queue.BatchObservations
import LeanQueueingTheory.Queue.CountPGFMoment

/-! # Arbitrary-time and departure populations of a batch queue

Combining the departure recursion with the observed transition measure
gives the arbitrary-time PGF. Its finite first moment follows from the
second moment of the service-period count; it need not be assumed. -/
namespace LeanQueueingTheory.Queue.BatchWaiting
open MeasureTheory ProbabilityTheory Set Filter VacationEmbedded
open scoped NNReal Topology MeasureTheory
variable (P Q C A : Measure ℕ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure C] [IsProbabilityMeasure A] {r d : ℝ≥0}

theorem time_pgf (flow : (edges P Q C r d).fst = (edges P Q C r d).snd) (hr : 0<r)
    (stat : output Q C A = Q) (positive : ∀ᵐ b ∂C, b≠0)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C)
    (ha : Integrable (fun n : ℕ => (n:ℝ)) A) (stable : sizeMean A<1) {z : ℝ} (hz : z ∈ Ico 0 1) :
    G P z = (1-sizeMean A)*(1-z)*G A z/(G A z-z) := by
  have hzc : z ∈ Icc 0 1 := ⟨hz.1,hz.2.le⟩
  have gc : G C z ≤ z := by
    calc
      _ ≤ ∫ _ : ℕ, z ∂C := integral_mono_ae (integral_power C measurable_id hzc) (integrable_const z)
        (positive.mono fun n hn => by simpa using pow_le_pow_of_le_one hz.1 hz.2.le (Nat.one_le_iff_ne_zero.mpr hn))
      _ = _ := by simp
  have cancel := (sub_pos.mpr (lt_of_le_of_lt gc hz.2)).ne'
  have eq := flow_pgf P Q C r d flow hzc
  rw [customer_throughput P Q C r d flow hc] at eq
  have e : (1-G C z)*G P z = sizeMean C*(1-z)*G Q z := by
    apply mul_left_cancel₀ (show (r:ℝ) ≠ 0 from (show 0<(r:ℝ) from hr).ne')
    linear_combination -eq
  have step := balance Q C A positive stat hzc
  have zero := empty_mass Q C A positive stat hc ha
  change Q.real {0}*sizeMean C = 1-sizeMean A at zero
  apply (eq_div_iff (sub_pos.mpr (service_gap A ha stable hz)).ne').mpr
  apply mul_left_cancel₀ cancel
  calc
    _ = ((1-G C z)*G P z)*(G A z-z) := by ring
    _ = sizeMean C*(1-z)*(G Q z*(G A z-z)) := by rw [e]; ring
    _ = _ := by rw [step,←zero]; ring

/-- The queue length at an ordinary instant has expectation
a + E[A(A-1)]/(2(1-a)), with a the mean arrivals in one service.
The +a term includes the customer currently being served. -/
theorem time_mean (flow : (edges P Q C r d).fst = (edges P Q C r d).snd) (hr : 0<r)
    (stat : output Q C A = Q) (positive : ∀ᵐ b ∂C, b≠0)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C)
    (ha : Integrable (fun n : ℕ => (n:ℝ)) A) (ha₂ : Integrable (fun n : ℕ => (n:ℝ)^2) A)
    (hm : 0<sizeMean A) (stable : sizeMean A<1) :
    Integrable (fun n : ℕ => (n:ℝ)) P ∧ sizeMean P =
      sizeMean A+(sizeSecond A-sizeMean A)/(2*(1-sizeMean A)) := by
  let E := VacationBacklog.extra A
  let a := sizeMean A
  let := VacationBacklog.probability A ha hm
  have hE := VacationBacklog.mean_extra A ha hm ha₂
  have l := (((mean_slope A ha).const_mul (1-a)).add ((mean_slope E hE.1).const_mul a)).div
    (((G_limit E).const_mul a).const_sub 1) (by simpa [a] using (sub_pos.mpr stable).ne')
  apply finite_mean_of_slope
  have eq : ((1-a)*sizeMean A+a*sizeMean E)/(1-a*1) = sizeMean A+(sizeSecond A-sizeMean A)/(2*(1-sizeMean A)) := by
    have e : sizeMean E = (sizeSecond A-sizeMean A)/(2*sizeMean A) := hE.2
    rw [e]
    dsimp [a]
    field_simp [hm.ne',(sub_pos.mpr stable).ne']
  rw [←eq]
  apply l.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)),
    self_mem_nhdsWithin (s := Iio (1:ℝ))] with z ha' hz'
  change z<1 at hz'
  have hz : z ∈ Ico 0 1 := ⟨ha'.le,hz'⟩
  have extra := VacationBacklog.pgf A ha hm ⟨hz.1,hz.2.le⟩
  change (1-z)*(G E z*a)=1-G A z at extra
  have den := sub_pos.mpr (service_gap A ha stable hz)
  have e : G A z-z = (1-z)*(1-a*G E z) := by linarith only [extra,
    show (1-z)*(1-a*G E z)=1-z-(1-z)*(G E z*a) by ring]
  have dne : 1-a*G E z ≠ 0 := fun h => by rw [e,h,mul_zero] at den; exact lt_irrefl _ den
  have p := time_pgf P Q C A flow hr stat positive hc ha stable hz
  rw [e] at p
  change ((1-a)*((1-G A z)/(1-z))+a*((1-G E z)/(1-z)))/(1-a*G E z) = (1-G P z)/(1-z)
  change G P z = (1-a)*(1-z)*G A z/((1-z)*(1-a*G E z)) at p
  rw [p]
  field_simp [(sub_pos.mpr hz.2).ne',dne]
  ring

theorem departure_mean (flow : (edges P Q C r d).fst = (edges P Q C r d).snd) (hr : 0<r)
    (hp : Integrable (fun n : ℕ => (n:ℝ)) P) (hc : Integrable (fun n : ℕ => (n:ℝ)) C)
    (hg : 0<sizeMean C) (hc₂ : Integrable (fun n : ℕ => (n:ℝ)^2) C) :
    Integrable (fun n : ℕ => (n:ℝ)) Q ∧
    sizeMean Q = sizeMean P + (sizeSecond C-sizeMean C)/(2*sizeMean C) := by
  let := VacationBacklog.probability C hc hg
  have e := VacationBacklog.mean_extra C hc hg hc₂
  rw [departure_law P Q C r d flow hr hc hg,Measure.conv]
  have hi := (hp.comp_fst (VacationBacklog.extra C)).add (e.1.comp_snd P)
  constructor
  · rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable]
    change Integrable (fun z : ℕ × ℕ => ((z.1+z.2:ℕ):ℝ)) _
    simp only [Nat.cast_add]
    exact hi
  · rw [sizeMean,integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    simp only [Nat.cast_add]
    rw [integral_add (hp.comp_fst _) (e.1.comp_snd _),integral_fun_fst,integral_fun_snd]
    simp [sizeMean,sizeSecond,e.2]

end LeanQueueingTheory.Queue.BatchWaiting
