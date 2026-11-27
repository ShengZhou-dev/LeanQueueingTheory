import LeanQueueingTheory.Markov.FiniteStationaryRow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.MetricSpace.Sequences

/-! # Stationary laws from summably dominated occupation averages

A summable pointwise envelope rules out loss of mass at infinity. The kernel
and its initial distribution may live on any countable state space.
-/
namespace LeanQueueingTheory.Markov.StationaryLimit
open Filter Set
open scoped Topology
variable {E : Type*} [Countable E]

noncomputable def average (p : ℕ → E → ℝ) (n : ℕ) (i : E) :=
  (∑ k ∈ Finset.range (n+1),p k i)/(n+1)

theorem dominated_subsequence (p : ℕ → E → ℝ) (K : E → E → ℝ) (nn : ∀ n i,0≤p n i)
    (mass : ∀ n,HasSum (p n) 1) (sub : ∀ i j,K i j ∈ Icc 0 1)
    (step : ∀ n j, HasSum (fun i => p n i*K i j) (p (n+1) j))
    (b : E → ℝ) (summ : Summable b) (bound : ∀ n i,p n i≤b i)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    ∃ π : E → ℝ, (∀ i,π i ∈ Icc 0 (b i)) ∧ HasSum π 1 ∧
      (∀ j, HasSum (fun i => π i*K i j) (π j)) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, Tendsto (fun n => average p (u (σ n)) i) atTop (𝓝 (π i)) := by
  classical
  have av (n : ℕ) (i : E) : average p n i ∈ Icc 0 (b i) := by
    refine ⟨div_nonneg (Finset.sum_nonneg (fun k _ => nn k i)) (by positivity),?_⟩
    apply (div_le_iff₀ (by positivity : (0:ℝ)<n+1)).mpr
    calc
      _ ≤ ∑ _k ∈ Finset.range (n+1),b i := Finset.sum_le_sum fun k _ => bound k i
      _ = _ := by simp [mul_comm]
  have total (n : ℕ) : HasSum (average p n) 1 := by
    have h := (hasSum_sum (s := Finset.range (n+1)) (fun k _ => mass k)).div_const (n+1:ℝ)
    unfold average
    simpa [show (n:ℝ)+1≠0 by positivity] using h
  have small (n : ℕ) (i : E) : average p n i≤1 :=
    (total n).summable.le_tsum i (fun j _ => (av n j).1) |>.trans_eq (total n).tsum_eq
  let A := fun n (i : E) => (⟨average p n i,(av n i).1,small n i⟩ : unitInterval)
  obtain ⟨a,σ,inc,lim⟩ := CompactSpace.tendsto_subseq (A ∘ u)
  let φ := u ∘ σ
  let π := fun i => (a i:ℝ)
  have conv (i : E) : Tendsto (fun n => average p (φ n) i) atTop (𝓝 (π i)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp lim i)
  have bd (i : E) : π i ∈ Icc 0 (b i) := isClosed_Icc.mem_of_tendsto (conv i) (.of_forall (fun n => av (φ n) i))
  have dom (n : ℕ) (i : E) : ‖average p (φ n) i‖ ≤ b i := by
    rw [Real.norm_eq_abs,abs_of_nonneg (av _ _).1]; exact (av _ _).2
  have T := tendsto_tsum_of_dominated_convergence summ conv (.of_forall dom)
  change Tendsto (fun n => ∑' i,average p (φ n) i) _ _ at T
  simp_rw [(total _).tsum_eq] at T
  have st := summ.of_nonneg_of_le (fun i => (bd i).1) (fun i => (bd i).2)
  refine ⟨π,bd,st.hasSum_iff.mpr (tendsto_nhds_unique T tendsto_const_nhds),?_,σ,inc,conv⟩
  intro j
  have Astep (n : ℕ) : HasSum (fun i => average p n i*K i j) (average (fun k => p (k+1)) n j) := by
    have h := (hasSum_sum (s := Finset.range (n+1)) (fun k _ => step k j)).div_const (n+1:ℝ)
    apply h.congr_fun; intro i; simp [average,←Finset.sum_mul]; ring
  have delta (n : ℕ) : average (fun k => p (k+1)) n j - average p n j =
      (p (n+1) j-p 0 j)/(n+1) := by
    rw [average,average,←sub_div,div_left_inj' (by positivity)]
    have h := Finset.sum_range_succ' (fun k => p k j) (n+1)
    rw [Finset.sum_range_succ] at h; linarith
  have error : Tendsto (fun n => (p (n+1) j-p 0 j)/(n+1:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (b j + b j) |>.comp (tendsto_add_atTop_nat 1))
    apply Eventually.of_forall; intro n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<n+1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (nn _ _),abs_of_nonneg (nn _ _)]; exact add_le_add (bound _ _) (bound _ _))
  have nextlim := (conv j).add (error.comp (hu.comp inc.tendsto_atTop))
  rw [add_zero] at nextlim
  have B (i : E) : Summable (fun x => π x*K x i) := summ.of_nonneg_of_le
    (fun x => mul_nonneg (bd x).1 (sub x i).1) (fun x => (mul_le_of_le_one_right (bd x).1 (sub x i).2).trans (bd x).2)
  have h := tendsto_tsum_of_dominated_convergence summ (fun i => (conv i).mul_const (K i j))
    (.of_forall fun n i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (av _ _).1 (sub i j).1)]
      exact (mul_le_of_le_one_right (av _ _).1 (sub i j).2).trans (av _ _).2)
  change Tendsto (fun n => ∑' i,average p (φ n) i*K i j) _ _ at h
  simp_rw [(Astep _).tsum_eq] at h
  apply (B j).hasSum_iff.mpr
  apply tendsto_nhds_unique h
  apply nextlim.congr; intro n
  change average p (φ n) j + (p (φ n+1) j-p 0 j)/((φ n:ℝ)+1) = _
  linarith only [delta (φ n)]

theorem dominated_chain (p : ℕ → E → ℝ) (K : E → E → ℝ) (nn : ∀ n i,0≤p n i)
    (mass : ∀ n,HasSum (p n) 1) (sub : ∀ i j,K i j ∈ Icc 0 1)
    (step : ∀ n j, HasSum (fun i => p n i*K i j) (p (n+1) j))
    (b : E → ℝ) (summ : Summable b) (bound : ∀ n i,p n i≤b i) :
    ∃ π : E → ℝ, (∀ i,π i ∈ Icc 0 (b i)) ∧ HasSum π 1 ∧
      ∀ j, HasSum (fun i => π i*K i j) (π j) := by
  obtain ⟨π,bd,hm,inv,_⟩ := dominated_subsequence p K nn mass sub step b summ bound id tendsto_id
  exact ⟨π,bd,hm,inv⟩

end LeanQueueingTheory.Markov.StationaryLimit
