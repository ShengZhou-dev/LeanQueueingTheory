import LeanQueueingTheory.Markov.MarkedEpochs

/-! # A finite superinvariant restriction agreeing at one state -/
namespace LeanQueueingTheory.Markov.MarkedEpochs
open scoped ENNReal
variable {I : Type*}

theorem finite_ext {a b : Row I} (le : a≤b) (fin : (∑' i,b i)≠⊤)
    (total : ∑' i,a i=∑' i,b i) : a=b := by
  classical
  funext j
  apply le_antisymm (le j)
  by_contra! lt
  have e₁:=ENNReal.tsum_eq_add_tsum_ite (f := a) j
  have e₂:=ENNReal.tsum_eq_add_tsum_ite (f := b) j
  have nf:=(ENNReal.add_ne_top.mp (e₁.symm.trans_ne (total.trans_ne fin))).2
  have off : (∑' i,if i=j then 0 else a i)≤∑' i,if i=j then 0 else b i :=
    ENNReal.tsum_le_tsum (fun i => by by_cases hi : i=j <;> simp [hi,le i])
  exact (ENNReal.add_lt_add_of_lt_of_le nf lt off).ne (e₁.symm.trans (total.trans e₂))

/-- Replacing an upper tail by its minimal sourced solution can only
decrease boundary inflow. Equality at an anchor of a communicating finite
invariant measure forces equality everywhere. -/
theorem anchor (K : Block I) (rows : ∀ i,∑' j,K i j=1) (p : PMF I) (stat : act p K=p)
    (q : Row I) (le : q≤p) (super : act q K≤q) (o : I) (same : q o=p o)
    (reach : ∀ i,Relation.ReflTransGen (fun i j => 0<K i j) i o) : q=p := by
  have finite : (∑' i,q i)≠⊤ := ((ENNReal.tsum_le_tsum le).trans_lt (p.tsum_coe ▸ ENNReal.one_lt_top)).ne
  have norm : (∑' j,act q K j)=∑' i,q i := by
    unfold act; rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left,rows,mul_one]
  have inv:=finite_ext super finite norm
  let d : Row I:=fun i => p i-q i
  have parts : q+d=p:=funext fun i => add_tsub_cancel_of_le (le i)
  have flow : act d K=d := by
    have e:=add_act q d K
    rw [parts,stat,inv,←parts] at e
    funext i
    exact (ENNReal.add_right_inj (le i |>.trans_lt (p.apply_lt_top i)).ne).mp (congrFun e.symm i)
  have zero : d o=0 := by simp [d,same]
  have back {i j : I} (edge : 0<K i j) (z : d j=0) : d i=0 := by
    have h : d i*K i j≤0 := (ENNReal.le_tsum (f := fun k => d k*K k j) i).trans_eq ((congrFun flow j).trans z)
    exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp h)).resolve_right edge.ne'
  have backpath {i j : I} (path : Relation.ReflTransGen (fun i j => 0<K i j) i j) : d j=0 → d i=0 := by
    induction path with
    | refl => exact id
    | tail _ e ih => exact fun z => ih (back e z)
  have vanish (i : I) := backpath (reach i) zero
  funext i
  exact le_antisymm (le i) (tsub_eq_zero_iff_le.mp (vanish i))

end LeanQueueingTheory.Markov.MarkedEpochs
