import LeanQueueingTheory.Queue.RenewalRoot

/-! # Convergence of the textbook GI/M/s scalar iteration -/
namespace LeanQueueingTheory.Queue.RenewalRoot
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal

/-- A continuous increasing map on a closed interval has a limiting fixed
point for iteration begun at either endpoint when the interval is invariant. -/
private theorem iter_limit {F : ℝ → ℝ} {a b x : ℝ} (ab : a≤b)
    (self : MapsTo F (Icc a b) (Icc a b)) (mono : MonotoneOn F (Icc a b))
    (cont : ContinuousOn F (Icc a b)) (hx : x=a ∨ x=b) :
    ∃ y ∈ Icc a b,F y=y ∧ Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 y) := by
  let f (n : ℕ) := F^[n] x
  have inside : x∈Icc a b := by rcases hx with h|h <;> simp [h,ab]
  have mem (n : ℕ) : f n ∈ Icc a b := self.iterate n inside
  have advance (n : ℕ) : f (n+1)=F (f n) := iterate_succ_apply' ..
  have limit : ∃ y,Tendsto f atTop (𝓝 y) := by
    rcases hx with h|h
    · have inc (n : ℕ) : f n≤f (n+1) := by
        induction n with
        | zero => simpa only [f,iterate_zero_apply,h] using (mem 1).1
        | succ n ih => calc
            _ = F (f n) := advance n
            _ ≤ F (f (n+1)) := mono (mem n) (mem (n+1)) ih
            _ = _ := (advance (n+1)).symm
      exact ⟨_,tendsto_atTop_ciSup (monotone_nat_of_le_succ inc) ⟨b,by rintro _ ⟨n,rfl⟩; exact (mem n).2⟩⟩
    · have dec (n : ℕ) : f (n+1)≤f n := by
        induction n with
        | zero => simpa only [f,iterate_zero_apply,h] using (mem 1).2
        | succ n ih => calc
            _ = F (f (n+1)) := advance (n+1)
            _ ≤ F (f n) := mono (mem (n+1)) (mem n) ih
            _ = _ := (advance n).symm
      exact ⟨_,tendsto_atTop_ciInf (antitone_nat_of_succ_le dec) ⟨a,by rintro _ ⟨n,rfl⟩; exact (mem n).1⟩⟩
  obtain ⟨y,hy⟩ := limit
  have hmem := isClosed_Icc.mem_of_tendsto hy (Eventually.of_forall mem)
  have hF := (cont y hmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hy,Eventually.of_forall mem⟩)
  exact ⟨y,hmem,tendsto_nhds_unique hF (show Tendsto (F ∘ f) atTop (𝓝 y) from
    (hy.comp (tendsto_add_atTop_nat 1)).congr (fun n => advance n)),hy⟩

variable (P : Measure ℕ) [IsProbabilityMeasure P]
theorem pgf_mono : MonotoneOn (pgf P) (Icc 0 1) := by
  intro x hx y hy h
  have hi {z : ℝ} (hz : z∈Icc 0 1) : Integrable (fun n : ℕ => z^n) P := by
    apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun n => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 _)]; exact pow_le_one₀ hz.1 hz.2
  exact integral_mono (hi hx) (hi hy) (fun _ => pow_le_pow_left₀ hx.1 h _)

theorem iterate_pgf (mean : Integrable (fun n : ℕ => (n:ℝ)) P) (super : 1<∫ n : ℕ,(n:ℝ) ∂P)
    (zeroAtom : 0<P.real {0}) {z : ℝ} (hz : z∈Ioo 0 1) (fix : pgf P z=z)
    {start : ℝ} (hs : start∈Ioo 0 1) : Tendsto (fun n : ℕ => (pgf P)^[n] start) atTop (𝓝 z) := by
  have zI : z∈Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have sI : start∈Icc 0 1 := ⟨hs.1.le,hs.2.le⟩
  have fz := factor P zI
  rw [fix] at fz
  have one : slope P z=1 := sub_eq_zero.mp ((mul_eq_zero.mp (show (1-z)*(slope P z-1)=0 by
    rw [mul_sub,fz,mul_one,sub_self])).resolve_left (sub_pos.mpr hz.2).ne')
  have fs := factor P sI
  have step_up (h : start≤z) : start≤pgf P start := by
    have le := (strict P mean super).monotoneOn sI zI h; rw [one] at le
    linarith only [fs,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hs.2.le)]
  have step_down (h : z≤start) : pgf P start≤start := by
    have le := (strict P mean super).monotoneOn zI sI h; rw [one] at le
    linarith only [fs,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hs.2.le)]
  let a:=min start z
  let b:=max start z
  have sub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc (le_min hs.1.le hz.1.le) (max_le hs.2.le hz.2.le)
  have lo : a≤pgf P a := by
    rcases le_total start z with h|h
    · simpa [a,min_eq_left h] using step_up h
    · simp [a,min_eq_right h,fix]
  have hi : pgf P b≤b := by
    rcases le_total start z with h|h
    · simp [b,max_eq_right h,fix]
    · simpa [b,max_eq_left h] using step_down h
  have ab : a≤b := (min_le_left ..).trans (le_max_left ..)
  have mono := (pgf_mono P).mono sub
  have self : MapsTo (pgf P) (Icc a b) (Icc a b) := fun _ h =>
    ⟨lo.trans (mono ⟨le_rfl,ab⟩ h h.1),(mono h ⟨ab,le_rfl⟩ h.2).trans hi⟩
  have endpoint : start=a ∨ start=b := (le_total start z).elim (fun h => Or.inl (min_eq_left h).symm) (fun h => Or.inr (max_eq_left h).symm)
  obtain ⟨y,h,eq,lim⟩ := iter_limit ab self mono ((pgf_continuous P).mono sub) endpoint
  have yI : y∈Ioo 0 1 := ⟨(lt_min hs.1 hz.1).trans_le h.1,h.2.trans_lt (max_lt hs.2 hz.2)⟩
  have unique := unique_root P mean super zeroAtom
  rwa [unique.unique ⟨yI,eq⟩ ⟨hz,fix⟩] at lim

/-- With a renewal gap law A, the mean number of potential completions
exceeds one precisely on the stable side. The iteration may start at the
offered load or at any other point strictly between zero and one. -/
theorem renewal_gap (A : Measure ℝ≥0) [IsProbabilityMeasure A] (g : ℝ≥0)
    (hm : Integrable (fun s : ℝ≥0 => (s:ℝ)) A) (stable : 1<(g:ℝ)*∫ s : ℝ≥0,(s:ℝ) ∂A) :
    let F := fun x : ℝ => ∫ s : ℝ≥0,Real.exp (-(g:ℝ)*(1-x)*s) ∂A
    ∃ z ∈ Ioo (0:ℝ) 1,F z=z ∧ (∀ u ∈ Ioo (0:ℝ) 1,F u=u → u=z) ∧
      ∀ start ∈ Ioo (0:ℝ) 1,Tendsto (fun n : ℕ => F^[n] start) atTop (𝓝 z) := by
  intro F
  let P:=Probability.Randomization.arrivals g ∘ₘ A
  have mean:=Probability.Randomization.integrable_service_count A g hm
  have super : 1<∫ n : ℕ,(n:ℝ) ∂P := (Probability.Randomization.service_count_mean A g hm) ▸ stable
  have atom := FiniteMG1.zero_arrivals_pos g A
  obtain ⟨z,⟨hz,root⟩,uniq⟩ := unique_root P mean super atom
  have eq : EqOn (pgf P) F (Icc 0 1) := fun x hx => Probability.Randomization.service_pgf A g hx
  refine ⟨z,hz,(eq ⟨hz.1.le,hz.2.le⟩).symm.trans root,fun u hu h => uniq u ⟨hu,(eq ⟨hu.1.le,hu.2.le⟩).trans h⟩,?_⟩
  intro start hs
  apply (iterate_pgf P mean super atom hz root hs).congr
  have maps : MapsTo (pgf P) (Icc 0 1) (Icc 0 1) := by
    intro x hx
    refine ⟨integral_nonneg (fun _ => pow_nonneg hx.1 _),?_⟩
    have top : pgf P 1=1 := by simp [pgf,P]
    exact (pgf_mono P hx ⟨zero_le_one,le_rfl⟩ hx.2).trans_eq top
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',←ih]; exact eq (maps.iterate n ⟨hs.1.le,hs.2.le⟩)

end LeanQueueingTheory.Queue.RenewalRoot
