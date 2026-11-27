import LeanQueueingTheory.Markov.DiscreteCompound

/-! # A one-phase counterexample to printed equation (7.1.50) -/
namespace LeanQueueingTheory.Markov.DiscretePH
open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A single phase with initial live probability a and return probability s. -/
noncomputable def single (a s : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    DiscretePH Unit where
  initial _ := a
  initial_nonneg _ := ha.1
  subprob := by simpa using ha.2
  step _ _ := s
  nonneg _ _ := hs.1
  row_le _ := by simpa using hs.2.le
  proper := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y h
    ext i
    have eq := congrFun h i
    simp only [mulVec,dotProduct,Fintype.sum_unique] at eq
    cases i
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs.2.ne') (a := 1-s)
    exact eq

noncomputable def coin := single (1/2) 0 (by constructor <;> norm_num) (by constructor <;> norm_num)
noncomputable def geometricCount := single 1 (1/2) (by constructor <;> norm_num) (by constructor <;> norm_num)

/-- Equation (7.1.49) gives live mass 2/3. The extra factor 1/2
in the printed restart term then gives return probability 1/6. -/
theorem printed_parameters :
    let h := geometricCount.skips coin.atom ()
    coin.initial () * coin.compoundRow geometricCount () = 2/3 ∧
    coin.step () () + (1-coin.atom)*coin.exit ()*coin.initial ()*(h () * geometricCount.step () ()) = 1/6 ∧
    (coin.compound geometricCount).step ((),()) ((),()) = 1/3 := by
  have id := congrArg (fun A : Matrix Unit Unit ℝ => A () ()) (geometricCount.skips_balance coin.atom_mem)
  have eq : geometricCount.skips coin.atom () () = 4/3 := by
    change geometricCount.skips coin.atom () () - coin.atom*(geometricCount.restart coin.atom () ()) = 1 at id
    simp only [restart,Matrix.mul_apply,Fintype.sum_unique] at id
    norm_num [coin,geometricCount,single,atom] at id ⊢
    linarith
  dsimp only
  simp only [compound,compoundRow,vecMul,dotProduct,Fintype.sum_unique,PhaseType.RandomSum.block,if_true,restart,Matrix.mul_apply,eq]
  norm_num [coin,geometricCount,single,exit,atom]

/-- Directly evaluable positive-time mass of the actual independent random sum. -/
theorem compound_one : (coin.compound geometricCount).mass 1 = 4/9 := by
  have a := printed_parameters.1
  have s := printed_parameters.2.2
  change (∑ p : Unit × Unit, (coin.compound geometricCount).initial p *
    (((coin.compound geometricCount).step^0) *ᵥ (coin.compound geometricCount).exit) p) = _
  simp only [pow_zero,one_mulVec,Fintype.sum_prod_type,Fintype.sum_unique]
  change coin.initial ()*coin.compoundRow geometricCount () * (1-∑ p, (coin.compound geometricCount).step ((),()) p) = _
  rw [a,Fintype.sum_prod_type]
  simpa only [Fintype.sum_unique,s] using (by norm_num : (2:ℝ)/3 * (1-1/3)=4/9)

theorem printed_not_law :
    Probability.RandomCountSum.sums coin.pmf.toMeasure ∘ₘ geometricCount.pmf.toMeasure ≠
      (single (2/3) (1/6) (by constructor <;> norm_num) (by constructor <;> norm_num)).pmf.toMeasure := by
  rw [coin.compound_law]
  intro he
  have h := congrArg (fun P : Measure ℕ => P.real {1}) he
  have prob {I : Type} [Fintype I] [DecidableEq I] (D : DiscretePH I) :
      D.pmf.toMeasure.real {1} = D.mass 1 := by
    rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (D.mass_nonneg _)
  change (coin.compound geometricCount).pmf.toMeasure.real {1} = _ at h
  rw [prob,prob,compound_one] at h
  simp only [mass,rowHit,pow_zero,one_mulVec] at h
  norm_num [single,exit,dotProduct] at h

end LeanQueueingTheory.Markov.DiscretePH
