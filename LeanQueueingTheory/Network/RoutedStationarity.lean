import LeanQueueingTheory.Network.RoutedPalm

/-! # Product law and reversal for a network of locally balanced nodes -/
namespace LeanQueueingTheory.Network.RoutedNodes
open MeasureTheory ProbabilityTheory NodeTransfer Markov.MarkedRows ContinuousTime
open scoped ENNReal NNReal
theorem physical_rate {r c : ℝ≥0} (hc : 0<c) (h : r≤c) :
    Probability.Poisson.keptRate c (fraction r c hc h)=r := by
  change c*(r/c)=r
  rw [mul_comm,div_mul_cancel₀ _ hc.ne']

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] {E : I → Type*}
  (S : Nodes I C E) (traffic : I × C → ℝ≥0) (w : (i : I) → E i → ℝ≥0∞)

omit [Fintype I] [DecidableEq I] in
theorem of_isolated (A : ∀ k x,total (S.arrival k) x=1)
    (cap : ∀ i x,total (S.remainder i) x + ∑ c,total (S.departure (i,c)) x=S.capacity i)
    (D : ∀ k x,push (w k.1) (S.departure k) x=(traffic k:ℝ≥0∞)*w k.1 x)
    (finite : ∀ i x,w i x ≠ ∞)
    (station : ∀ i x,push (w i) (S.remainder i) x+
      (∑ c,((traffic (i,c):ℝ≥0∞)*push (w i) (S.arrival (i,c)) x+push (w i) (S.departure (i,c)) x))=
      ((S.capacity i:ℝ≥0∞)+∑ c,(traffic (i,c):ℝ≥0∞))*w i x) : LocalBalance S traffic w := by
  refine ⟨A,cap,D,fun i x => ?_⟩
  have h := station i x
  have dep (c : C) : push (w i) (S.departure (i,c)) x=(traffic (i,c):ℝ≥0∞)*w i x := D (i,c) x
  simp only [dep,Finset.sum_add_distrib,← Finset.sum_mul,← add_assoc,add_mul] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.coe_ne_top)) (finite i x))).mp h

variable [∀ i,MeasurableSpace (E i)] [∀ i,Countable (E i)] [∀ i,MeasurableSingletonClass (E i)]
  [MeasurableSpace (Label I C)] [MeasurableSingletonClass (Label I C)] [Nonempty (Label I C)]
  (R : Routing (I × C)) (e : I × C → ℝ≥0) (π : (i : I) → Measure (E i)) [∀ i,IsProbabilityMeasure (π i)]
  {S traffic} (b : LocalBalance S traffic (fun i z => π i {z}))
  (t : R.Traffic e traffic) (hc : 0<speed S e) (f g : I × C → Bool)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (N : CountPath Ω)
  (clock : IsPoissonProcess N (speed S e) P)

include t clock
theorem network_laws :
    let D := model R e b hc f g
    let q := fraction (kept g (outward R traffic)) (speed S e) hc (output_bound S R e traffic t g)
    let Q := Measure.pi π
    D.Properties (P := P) (speed := speed S e) N Q q ∧
    ∃ back : Model (Configuration E) (Label I C),
      back.Properties (P := P) (speed := speed S e) N Q D.p ∧ back.p=q ∧
      ∀ (n : ℕ) (states : ℕ → Configuration E) (labels : ℕ → Label I C),
        Q {states 0}*(∏ j ∈ Finset.range n,D.prob (labels j) (states j) (states (j+1)))=
        Q {states n}*(∏ j ∈ Finset.range n,back.prob (labels j) (states (j+1)) (states j)) := by
  intro D q Q
  have B : D.Balance (fun z => Q {z}) q := by
    have h := balance R e b t hc f g
    simpa only [Q,product_mass] using h
  obtain ⟨base,hbase⟩ := Q.toPMF.support_nonempty
  have pos : Q {base}≠0 := hbase
  let finite := fun z : Configuration E => measure_ne_top Q {z}
  exact ⟨D.properties N clock Q q B,Model.reverse B finite base pos,
    (Model.reverse B finite base pos).properties N clock Q D.p (Model.reverse_balance B finite base pos),rfl,
    Model.path_reverse B finite base pos⟩

end LeanQueueingTheory.Network.RoutedNodes
