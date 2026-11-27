import LeanQueueingTheory.NetworkCalculus.DelayExample

/-! # A stochastic delay bound under a busy-period service guarantee
When a tagged input remains outstanding at t+d, a busy interval starts at or
before t. Its service curve is charged against a deficit uniform up to horizon T.
The service estimate therefore still covers the last packet during a traffic gap.
-/
namespace LeanQueueingTheory.NetworkCalculus
open MeasureTheory Set
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Service supplied since a busy-period start, with a common upper bound on
the service deficit across all observations up to T. -/
def BusyService (A D : Flow Ω) (β : Curve) (Y : Ω → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∀ ω t d T, t+d ≤ T → D ω (t+d) < A ω t →
    ∃ u v, u+v=t ∧ A ω u + β (v+d) ≤ D ω (t+d) + Y ω T

theorem busy_delay {P : Measure Ω} {A D : Flow Ω} {α β f g : Curve} {Y : Ω → ℝ≥0 → ℝ≥0∞}
    (ha : VBC P A α f) (hm : Monotone β) (hb : BusyService A D β Y)
    (hy : ∀ T, Tail P (fun ω => Y ω T) g) (x t : ℝ≥0) :
    P {ω | horizontal (fun s => α s+x) β < delay (A ω) (D ω) t} ≤ conv f g x := by
  let H := horizontal (fun s => α s+x) β
  by_cases hH : H = ⊤
  · change P {ω | H < _} ≤ _
    simp [hH]
  lift H to ℝ≥0 using hH with h he
  have Hdef : horizontal (fun s => α s+x) β = (h : ℝ≥0∞) := he.symm
  let T := t+h+1
  apply le_conv
  rintro a b rfl
  apply (measure_mono ?_).trans ((measure_union_le
    {ω | (a : ℝ≥0∞) < virtual (A ω) α t} {ω | (b : ℝ≥0∞) < Y ω T}).trans
      (add_le_add (ha t a) (hy T b)))
  intro ω hlate
  by_contra! hgood
  have good : virtual (A ω) α t ≤ a ∧ Y ω T ≤ b := by
    simpa only [mem_union,mem_ofPred_eq,not_or,not_lt] using hgood
  change horizontal _ β < delay _ _ t at hlate
  rw [Hdef] at hlate
  have hh₁ : (h : ℝ≥0∞) < (↑(h+1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (by linarith)
  obtain ⟨d,hd,hupper⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hlate hh₁)
  have hW := lt_of_lt_of_le hupper (min_le_left ..)
  have htime : t+d ≤ T := by
    have hh := ENNReal.coe_lt_coe.mp (lt_of_lt_of_le hupper (min_le_right ..))
    dsimp [T]; linarith
  have hD : D ω (t+d) < A ω t := by
    by_contra! hc
    exact (not_lt_of_ge (iInf_le_of_le ⟨d,hc⟩ le_rfl : delay (A ω) (D ω) t ≤ d)) hW
  obtain ⟨u,v,hv,hserv⟩ := hb ω t d T htime hD
  have hdist : delay (fun s => α s+(a+b : ℝ≥0)) β v < (d : ℝ≥0∞) :=
    lt_of_le_of_lt (le_iSup (delay (fun s => α s+(a+b : ℝ≥0)) β) v) (Hdef.trans_lt hd)
  obtain ⟨k,hk⟩ := iInf_lt_iff.mp hdist
  have hβ : α v + ((a+b : ℝ≥0) : ℝ≥0∞) ≤ β (v+d) :=
    k.property.trans (hm (add_le_add (le_refl v) (ENNReal.coe_lt_coe.mp hk).le))
  have hbound : A ω t + (b : ℝ≥0∞) ≤ D ω (t+d) + (b : ℝ≥0∞) := calc
    _ ≤ ((a : ℝ≥0∞)+(A ω u+α v)) + b := add_le_add ((virtual_le.mp good.1) u v hv) le_rfl
    _ = A ω u + (α v + ((a+b : ℝ≥0) : ℝ≥0∞)) := by rw [ENNReal.coe_add]; ac_rfl
    _ ≤ _ := (add_le_add le_rfl hβ).trans (hserv.trans (add_le_add le_rfl good.2))
  exact (not_le_of_gt hD) ((ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp hbound)

end LeanQueueingTheory.NetworkCalculus
