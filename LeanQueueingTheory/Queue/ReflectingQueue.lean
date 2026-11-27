import LeanQueueingTheory.Queue.PathSpectrum
import LeanQueueingTheory.Markov.FiniteExponentialKernel

/-! # Finite-capacity M/M/1 in symmetric coordinates

The states count customers (including the customer in service). In terms of
q = sqrt(load), a forward edge has rate μ q² and a backward edge rate μ.
Arrivals at the full state and service proposals at zero preserve the count. -/
namespace LeanQueueingTheory.Queue.PathModes
open LeanQueueingTheory.Markov Matrix Finset
open scoped Matrix
variable {n : ℕ}

noncomputable def rates (q μ : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun j r => -μ / q^j.val * stiffness q j r * q^r.val

private theorem edge_off (q : ℝ) (i : Fin n) {j r : Fin (n+1)} (h : j ≠ r) :
    incidence q i j * incidence q i r =
    (if i.castSucc = j ∧ i.succ = r then -q else 0) +
      (if i.succ = j ∧ i.castSucc = r then -q else 0) := by
  have hn : i.succ ≠ i.castSucc := ne_of_gt ((Fin.castSucc_lt_succ : i.castSucc < i.succ))
  simp only [incidence]
  split_ifs <;> grind

theorem stiffness_adjacent (q : ℝ) (i : Fin n) :
    stiffness q i.castSucc i.succ = -q ∧ stiffness q i.succ i.castSucc = -q := by
  have a : stiffness q i.castSucc i.succ = -q := by
    rw [stiffness,Matrix.mul_apply]
    simp only [transpose_apply,edge_off q _ ((Fin.castSucc_lt_succ : i.castSucc < i.succ)).ne,Fin.castSucc_inj,
      Fin.succ_inj,and_self]
    have none (k : Fin n) : ¬ (k.succ = i.castSucc ∧ k.castSucc = i.succ) := by
      rintro ⟨h₁,h₂⟩
      have := congrArg Fin.val h₁
      have := congrArg Fin.val h₂
      simp only [Fin.val_succ,Fin.val_castSucc] at *
      omega
    simp [none]
  refine ⟨a,?_⟩
  have hh : (stiffness (n := n) q)ᵀ = stiffness q := by simp [stiffness,transpose_mul]
  exact (congrFun (congrFun hh i.succ) i.castSucc).symm.trans a

theorem adjacent_rates {q : ℝ} (hq : 0 < q) (μ : ℝ) (i : Fin n) :
    rates q μ i.castSucc i.succ = μ*q^2 ∧ rates q μ i.succ i.castSucc = μ := by
  simp only [rates,(stiffness_adjacent q i).1,(stiffness_adjacent q i).2,
    Fin.val_succ,Fin.val_castSucc,pow_succ]
  constructor <;> field_simp

theorem nonadjacent_rate (q μ : ℝ) (j r : Fin (n+1)) (h : j ≠ r)
    (hu : j.val+1 ≠ r.val) (hd : r.val+1 ≠ j.val) : rates q μ j r = 0 := by
  have hz (i : Fin n) : incidence q i j * incidence q i r = 0 := by
    rw [edge_off q i h]
    have hu' : ¬ (i.castSucc = j ∧ i.succ = r) := by rintro ⟨rfl,rfl⟩; exact hu rfl
    have hd' : ¬ (i.succ = j ∧ i.castSucc = r) := by rintro ⟨rfl,rfl⟩; exact hd rfl
    simp [hu',hd']
  simp [rates, stiffness, Matrix.mul_apply, hz]

theorem off_nonneg {q μ : ℝ} (hq : 0 < q) (hμ : 0 ≤ μ) (j r : Fin (n+1)) (h : j ≠ r) :
    0 ≤ rates q μ j r := by
  by_cases hu : j.val+1=r.val
  · let i : Fin n := ⟨j.val,by omega⟩
    have hj : i.castSucc=j := Fin.ext rfl
    have hr : i.succ=r := Fin.ext hu
    rw [← hj,← hr,(adjacent_rates hq μ i).1]
    positivity
  by_cases hd : r.val+1=j.val
  · let i : Fin n := ⟨r.val,by omega⟩
    have hj : i.succ=j := Fin.ext hd
    have hr : i.castSucc=r := Fin.ext rfl
    rw [← hj,← hr,(adjacent_rates hq μ i).2]
    exact hμ
  rw [nonadjacent_rate q μ j r h hu hd]

theorem generator_balanced (q μ : ℝ) (j : Fin (n+1)) : ∑ r, rates q μ j r = 0 := by
  have h := congrFun (eigen (n := n) q 0) j
  simp only [column,Fin.cases_zero,energy,zero_smul,Pi.zero_apply] at h
  calc
    _ = -μ/q^j.val * (stiffness q *ᵥ (fun r => q^r.val)) j := by
      simp [rates,mulVec,dotProduct,Finset.mul_sum,mul_assoc]
    _ = _ := by rw [h,mul_zero]

noncomputable def generator {q μ : ℝ} (hq : 0 < q) (hμ : 0 ≤ μ) :
    ConservativeGenerator (Fin (n+1)) :=
  ⟨rates q μ,off_nonneg hq hμ, generator_balanced q μ⟩

end LeanQueueingTheory.Queue.PathModes
