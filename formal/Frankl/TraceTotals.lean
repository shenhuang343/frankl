module

public import Frankl.TraceClasses

/-!
# Marked balances for a family assembled from exterior traces
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V W : Finset α} {i j : α}
  {β : Type*} {S : Finset β}


variable {T D : β → CubeFamily α} {G : CubeFamily α}

lemma read_trace (d : Disjoint U W) (a : A ⊆ U.powerset) (b : B ⊆ W.powerset)
    (x : X ∈ box A B) : X ∩ W ∈ B := by
  obtain ⟨Y,y,Z,z,rfl⟩ := box_elim x
  rw [union_comm Y Z,pair_left d.symm (mem_powerset.mp (b z)) (mem_powerset.mp (a y))]
  exact z

lemma box_disjoint (d : Disjoint U W) (a : A ⊆ U.powerset) (b : B ⊆ W.powerset)
    (h : H ⊆ U.powerset) (k : K ⊆ W.powerset) (s : Disjoint B K) :
    Disjoint (box A B) (box H K) :=
  disjoint_left.mpr fun _ x y => disjoint_left.mp s (read_trace d a b x) (read_trace d h k y)

lemma empty_disjoint (d : Disjoint U W) (a : A ⊆ U.powerset)
    (h : H ⊆ U.powerset) (k : K ⊆ W.powerset) (s : ∅ ∉ K) :
    Disjoint A (box H K) := by
  refine disjoint_left.mpr fun X x y => s ?_
  have r := read_trace d h k y
  rwa [disjoint_iff_inter_eq_empty.mp (d.mono_left (mem_powerset.mp (a x)))] at r

theorem merge_mark (g : Traces S W D G) (d : Disjoint U W) (a : A ⊆ U.powerset)
    (b : ∀ i ∈ S, T i ⊆ U.powerset) (hj : j ∈ U) :
    mark j (mergeRows U S A G T D) = mark j A + ∑ i ∈ S, (#(D i):ℝ)*mark j (T i) := by
  let f := fun i => box (T i) (D i)
  have p : (S : Set β).PairwiseDisjoint f := by
    intro u hu v hv e
    refine box_disjoint d (b _ hu) (g.sub _ hu) (b _ hv) (g.sub _ hv) ?_
    refine disjoint_left.mpr fun X x y => disjoint_left.mp (g.apart _ hu) x ?_
    simpa only [union_self] using g.mixed u hu v hv e X x X y
  have r : Disjoint A (S.biUnion f) :=
    (disjoint_biUnion_right ..).mpr fun i u => empty_disjoint d a (b _ u) (g.sub _ u) (g.fresh _ u)
  have s : Disjoint (A ∪ S.biUnion f) (box U.powerset G) := by
    refine disjoint_union_left.mpr ⟨empty_disjoint d a Subset.rfl g.fit g.out,?_⟩
    exact (disjoint_biUnion_left ..).mpr fun i u =>
      box_disjoint d (b _ u) (g.sub _ u) Subset.rfl g.fit (g.apart _ u)
  have h : mark j (box U.powerset G) = 0 := by
    rw [box_mark d Subset.rfl g.fit hj,cube_mark hj,mul_zero]
  change mark j (A ∪ S.biUnion f ∪ box U.powerset G) = _
  rw [mark,sum_union s,sum_union r,sum_biUnion p]
  rw [show (∑ X ∈ box U.powerset G, if j ∈ X then (1:ℝ) else -1) = 0 from h,add_zero]
  exact congrArg (mark j A + ·) (sum_congr rfl fun i u => box_mark d (b i u) (g.sub i u) hj)

end Frankl.SmallExtension
