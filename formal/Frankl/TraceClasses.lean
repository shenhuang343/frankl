module

public import Frankl.CopyLabels

/-!
# Combining tests on disjoint classes of exterior traces
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V W : Finset α} {i j : α}
  {β : Type*} {S : Finset β}


variable {T D : β → CubeFamily α} {G : CubeFamily α}

structure Traces (S : Finset β) (W : Finset α) (D : β → CubeFamily α) (G : CubeFamily α) : Prop where
  fit : G ⊆ W.powerset
  out : ∅ ∉ G
  high : Rising W G
  sub : ∀ i ∈ S, D i ⊆ W.powerset
  fresh : ∀ i ∈ S, ∅ ∉ D i
  apart : ∀ i ∈ S, Disjoint (D i) G
  closed : ∀ i ∈ S, Joined (D i)
  mixed : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ X ∈ D i, ∀ Y ∈ D j, X ∪ Y ∈ G

def mergeRows (U : Finset α) (S : Finset β) (A G : CubeFamily α) (T D : β → CubeFamily α) :=
  A ∪ S.biUnion (fun i => box (T i) (D i)) ∪ box U.powerset G

lemma merge_fit (g : Traces S W D G) (a : A ⊆ U.powerset) (b : ∀ i ∈ S, T i ⊆ U.powerset) :
    mergeRows U S A G T D ⊆ (U ∪ W).powerset := by
  refine union_subset (union_subset (fun _ x =>
    mem_powerset.mpr ((mem_powerset.mp (a x)).trans subset_union_left)) ?_)
    (box_fit Subset.rfl g.fit)
  intro _ x
  obtain ⟨i,h,y⟩ := mem_biUnion.mp x
  exact box_fit (b i h) (g.sub i h) y

lemma outer_union (g : Traces S W D G)
    (x : X ∈ box U.powerset G) (y : Y ⊆ U ∪ W) : X ∪ Y ∈ box U.powerset G := by
  obtain ⟨B,h,C,p,rfl⟩ := box_elim x
  have e : B ∪ C ∪ Y = B ∪ (Y ∩ U) ∪ (C ∪ (Y ∩ W)) := by
    rw [union_union_union_comm,← inter_union_distrib_left,inter_eq_left.mpr y]
  rw [e]
  exact box_intro (mem_powerset.mpr (union_subset (mem_powerset.mp h) inter_subset_right))
    (upward g.high p subset_union_left (union_subset (mem_powerset.mp (g.fit p)) inter_subset_right))

lemma stable_product (t : Stable A B) (x : X ∈ box B C) (y : Y ∈ A) :
    X ∪ Y ∈ box B C := by
  obtain ⟨U,u,V,v,rfl⟩ := box_elim x
  rw [union_right_comm]
  exact box_intro (t.2 _ u _ y) v

lemma merge_joined (g : Traces S W D G) (a : A ⊆ U.powerset) (k : Joined A)
    (b : ∀ i ∈ S, T i ⊆ U.powerset) (t : ∀ i ∈ S, Stable A (T i)) :
    Joined (mergeRows U S A G T D) := by
  have fit := merge_fit g a b
  intro X x Y y
  have p := mem_powerset.mp (fit x)
  have q := mem_powerset.mp (fit y)
  unfold mergeRows at x y ⊢
  rcases mem_union.mp x with r|r
  case inr => exact mem_union_right _ (outer_union g r q)
  rcases mem_union.mp y with s|s
  case inr =>
    rw [union_comm X Y]
    exact mem_union_right _ (outer_union g s p)
  rcases mem_union.mp r with l|l <;> rcases mem_union.mp s with h|h
  · exact mem_union_left _ (mem_union_left _ (k _ l _ h))
  · obtain ⟨i,u,m⟩ := mem_biUnion.mp h
    rw [union_comm X Y]
    exact mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨i,u,stable_product (t _ u) m l⟩))
  · obtain ⟨i,u,m⟩ := mem_biUnion.mp l
    exact mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨i,u,stable_product (t _ u) m h⟩))
  obtain ⟨i,u,m⟩ := mem_biUnion.mp l
  obtain ⟨j,v,n⟩ := mem_biUnion.mp h
  by_cases d : i = j
  · subst j
    exact mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨i,u,box_closed (t _ u).1 (g.closed _ u) _ m _ n⟩))
  obtain ⟨B,e,C,f,rfl⟩ := box_elim m
  obtain ⟨R,hh,Q,z,rfl⟩ := box_elim n
  rw [union_union_union_comm]
  exact mem_union_right _ (box_intro (mem_powerset.mpr (union_subset
    (mem_powerset.mp (b i u e)) (mem_powerset.mp (b j v hh)))) (g.mixed i u j v d C f Q z))

end Frankl.SmallExtension
