import LeanQueueingTheory.Network.ProductBalance
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Gordon–Newell weights on a fixed-population state space -/
namespace LeanQueueingTheory.Network.ClosedProduct
open MeasureTheory
open scoped ENNReal NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

def states (I : Type*) [Fintype I] [DecidableEq I] (M : ℕ) :
    Finset (I → ℕ) := Finset.univ.piAntidiag M

@[simp] theorem mem_states (M : ℕ) (n : I → ℕ) : n ∈ states I M ↔ ∑ i, n i = M := by
  simp [states]

noncomputable def normalizer (w : I → ℕ → ℝ) (M : ℕ) := ∑ n ∈ states I M, productWeight w n

theorem normalizer_pos (w : I → ℕ → ℝ) (hw : ∀ i j, 0 < w i j) (M : ℕ) (o : I) :
    0 < normalizer w M := by
  have hn : Pi.single o M ∈ states I M := by simp
  exact Finset.sum_pos (fun n _ => Finset.prod_pos (fun i _ => hw i (n i))) ⟨_,hn⟩

noncomputable def mass (w : I → ℕ → ℝ) (M : ℕ) (n : I → ℕ) :=
  if n ∈ states I M then productWeight w n / normalizer w M else 0

theorem normalize (w : I → ℕ → ℝ) (hw : ∀ i j, 0 < w i j) (M : ℕ) (o : I) :
    ∑ n ∈ states I M, mass w M n = 1 := by
  simp only [mass, Finset.sum_ite_mem, Finset.inter_self, ← Finset.sum_div]
  exact div_self (normalizer_pos w hw M o).ne'

noncomputable def law (w : I → ℕ → ℝ) (hw : ∀ i j, 0 < w i j) (M : ℕ) (o : I) : PMF (I → ℕ) :=
  PMF.ofFinset (fun n => ENNReal.ofReal (mass w M n)) (states I M) (by
    rw [← ENNReal.ofReal_sum_of_nonneg, normalize w hw M o, ENNReal.ofReal_one]
    intro n hn
    simpa only [mass,if_pos hn,productWeight] using div_nonneg
      (Finset.prod_nonneg (fun i _ => (hw i (n i)).le)) (normalizer_pos w hw M o).le)
    (by intro n hn; simp [mass,hn])

theorem mass_eq (w : I → ℕ → ℝ) (hw : ∀ i j, 0 < w i j) (M : ℕ) (o : I) (n : I → ℕ) :
    (law w hw M o).toMeasure.real {n} = mass w M n := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n)]
  apply ENNReal.toReal_ofReal
  unfold mass
  split_ifs
  · exact div_nonneg (Finset.prod_nonneg (fun i _ => (hw i (n i)).le)) (normalizer_pos w hw M o).le
  · exact le_rfl

theorem transfer_preserves_population (n : I → ℕ) (i j : I) (hj : 0 < n j) :
    ∑ l, addCustomer (removeCustomer n j) i l = ∑ l, n l := by
  have ha (z : I → ℕ) (k : I) : (∑ l, addCustomer z k l) = (∑ l, z l) + 1 := by
    simp only [addCustomer, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
    rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ k)]
    omega
  rw [ha, ← ha (removeCustomer n j) j, restore n hj]

/-- On a populated destination, predecessor flows add up to the output at that
node. All predecessor states have the same fixed total as the observed state. -/
theorem closed_node_balance (R : Routing I) (x : I → ℝ≥0) (ht : R.Traffic (fun _ => 0) x)
    (w service : I → ℕ → ℝ) (h : ∀ i k, w i (k+1)*service i (k+1) = w i k*x i)
    (M : ℕ) (n : I → ℕ) (hn : n ∈ states I M) (j : I) (hj : 0 < n j) :
    let m := removeCustomer n j
    (∑ i, mass w M (addCustomer m i) * service i (m i+1) * R.route i j) = mass w M n * service j (n j) := by
  intro m
  have hh := node_balance R ht w service h n hj
  change productWeight w m * ((0 : ℝ≥0) : ℝ) + _ = _ at hh
  simp only [NNReal.coe_zero,mul_zero,zero_add] at hh
  have hm (i : I) : addCustomer m i ∈ states I M := (mem_states ..).mpr
    ((transfer_preserves_population n i j hj).trans ((mem_states ..).mp hn))
  simp only [mass, hm, hn, if_true, div_mul_eq_mul_div, ← Finset.sum_div]
  exact congrArg (· / normalizer w M) hh

/-- Local Gordon–Newell weight for state-dependent positive service rates. -/
noncomputable def localWeight (x : I → ℝ≥0) (d : I → ℕ → ℝ) (i : I) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (x i : ℝ) / d i (j+1)

omit [Fintype I] [DecidableEq I] in
theorem localWeight_pos (x : I → ℝ≥0) (hx : ∀ i, 0 < x i) (d : I → ℕ → ℝ)
    (hd : ∀ i j, 0 < d i (j+1)) (i : I) (k : ℕ) : 0 < localWeight x d i k :=
  Finset.prod_pos fun j _ => div_pos (by exact_mod_cast hx i) (hd i j)

omit [Fintype I] [DecidableEq I] in
theorem localWeight_step (x : I → ℝ≥0) (d : I → ℕ → ℝ) (hd : ∀ i j, 0 < d i (j+1))
    (i : I) (k : ℕ) : localWeight x d i (k+1) * d i (k+1) = localWeight x d i k * x i := by
  rw [localWeight, Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ (hd i k).ne']
  rfl

theorem gordon_newell_balance (R : Routing I) (x : I → ℝ≥0) (hx : ∀ i, 0 < x i)
    (ht : R.Traffic (fun _ => 0) x) (d : I → ℕ → ℝ) (hd : ∀ i k, 0 < d i (k+1))
    (M : ℕ) (o : I) (n : I → ℕ) (hn : n ∈ states I M) (j : I) (hj : 0 < n j) :
    let m := removeCustomer n j
    let p := (law _ (localWeight_pos x hx d hd) M o).toMeasure
    (∑ i, p.real {addCustomer m i} * d i (m i+1) * R.route i j) = p.real {n} * d j (n j) := by
  dsimp only
  simp_rw [mass_eq]
  exact closed_node_balance R x ht _ d (localWeight_step x d hd) M n hn j hj

end LeanQueueingTheory.Network.ClosedProduct
