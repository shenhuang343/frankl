module

public import Frankl.HalfProfile

/-!
# Edges between a subcube and the remaining vertices
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma mismatch (x : X ⊆ V) (y : X ∉ tile V S W) :
    ∃ i ∈ V, i ∉ S ∧ ¬(i ∈ X ↔ i ∈ W) := by
  by_contra! h
  exact y (tile_mem.mpr ⟨x,h⟩)

lemma unique_link (x : X ⊆ V) (n : X ∉ tile V S W)
    (y : Y ∈ tile V S W) (z : Z ∈ tile V S W) (p : dist X Y = 1) (q : dist X Z = 1) :
    Y = Z := by
  obtain ⟨i,u,v,b⟩ := mismatch x n
  have yy := (tile_mem.mp y).2 i u v
  have zz := (tile_mem.mp z).2 i u v
  ext j
  by_cases d : j = i
  · subst j
    exact yy.trans zz.symm
  have l := agree p (fun f => b (f.trans yy)) d
  have r := agree q (fun f => b (f.trans zz)) d
  exact l.symm.trans r

lemma link_count (a : A ⊆ V.powerset) (c : Box V C) :
    links (A \ C) (A ∩ C) ≤ #(A \ C) := by
  obtain ⟨S,_,W,rfl⟩ := c
  apply once
  intro X x Y y Z z
  obtain ⟨p,n⟩ := mem_sdiff.mp x
  exact unique_link (mem_powerset.mp (a p)) n (mem_inter.mp y).2 (mem_inter.mp z).2

lemma pieces (A C : CubeFamily α) : Disjoint (A \ C) (A ∩ C) ∧ A \ C ∪ A ∩ C = A := by
  constructor
  · exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_inter.mp y).2
  ext X
  simp only [mem_sdiff,mem_inter,mem_union]
  tauto

theorem internal_external (a : A ⊆ V.powerset) (c : Box V C) :
    arcs A ≤ 2*Frankl.F #(A ∩ C) + 2*Frankl.F #(A \ C) + 2*#(A \ C) := by
  have t := arcs_union (pieces A C).1
  rw [(pieces A C).2] at t
  have k := edge_max (show A ∩ C ⊆ V.powerset from inter_subset_left.trans a)
  have l := edge_max (show A \ C ⊆ V.powerset from sdiff_subset.trans a)
  have := link_count a c
  omega

def same (A : CubeFamily α) (W : Finset α) (i : α) :=
  A.filter fun X => i ∈ X ↔ i ∈ W

def diff (A : CubeFamily α) (W : Finset α) (i : α) :=
  A.filter fun X => ¬ (i ∈ X ↔ i ∈ W)

lemma separate (A : CubeFamily α) (W : Finset α) (i : α) :
    Disjoint (same A W i) (diff A W i) ∧ same A W i ∪ diff A W i = A := by
  constructor
  · exact disjoint_left.mpr fun _ x y => (mem_filter.mp y).2 (mem_filter.mp x).2
  ext X
  simp only [same,diff,mem_union,mem_filter]
  tauto

lemma different (x : X ∈ same A W i) (y : Y ∈ diff A W i) :
    ¬ (i ∈ X ↔ i ∈ Y) :=
  fun e => (mem_filter.mp y).2 (e.symm.trans (mem_filter.mp x).2)

lemma face_eq (a : A ⊆ V.powerset) (W : Finset α) (i : α) :
    same A W i ⊆ V.powerset ∧ diff A W i ⊆ V.powerset ∧
    #(same A W i) + #(diff A W i) = #A ∧
    arcs A = arcs (same A W i) + arcs (diff A W i) + 2 * links (same A W i) (diff A W i) ∧
    links (same A W i) (diff A W i) ≤ #(diff A W i) := by
  obtain ⟨u,v⟩ := separate A W i
  refine ⟨(filter_subset ..).trans a,(filter_subset ..).trans a,
    (card_union_of_disjoint u).symm.trans (congrArg card v),?_,?_⟩
  · exact (congrArg arcs v).symm.trans (arcs_union u)
  rw [links_symm]
  exact across (i:=i) fun _ x _ y e => different y x e.symm

lemma unchanged (A : CubeFamily α) (W : Finset α) (u : i ∈ V) (n : i ∉ S) :
    same A W i ∩ tile V S W = A ∩ tile V S W := by
  ext X
  constructor
  · intro h
    obtain ⟨x,t⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨(mem_filter.mp x).1,t⟩
  intro h
  obtain ⟨x,t⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨x,(tile_mem.mp t).2 i u n⟩,t⟩


lemma add_one (x : X ∈ same A W i ∩ tile V S W)
    (y : Y ∈ diff A W i) (a : A ⊆ V.powerset) (z : dist X Y = 1) :
    Y ∈ tile V (insert i S) W := by
  obtain ⟨p,q⟩ := mem_inter.mp x
  apply tile_mem.mpr
  refine ⟨mem_powerset.mp (a (mem_filter.mp y).1),?_⟩
  intro j u n
  have b : j ≠ i := fun e => n (mem_insert.mpr (.inl e))
  have g : j ∉ S := fun e => n (mem_insert.mpr (.inr e))
  exact (agree z (different p y) b).symm.trans ((tile_mem.mp q).2 j u g)

lemma enlarged (a : A ⊆ V.powerset) (u : i ∈ V) (n : i ∉ S) (W : Finset α) :
    links (same A W i) (diff A W i) + #(A ∩ tile V S W) ≤
      #(same A W i \ tile V S W) + #(A ∩ tile V (insert i S) W) := by
  let P := same A W i
  let Q := diff A W i
  let C := tile V S W
  let K := tile V (insert i S) W
  have b : links (P \ C) Q ≤ #(P \ C) :=
    across (i:=i) fun _ x _ y => different (mem_sdiff.mp x).1 y
  have c : links (P ∩ C) Q ≤ #(Q ∩ K) := by
    have eq : links (P ∩ C) Q = links (P ∩ C) (Q ∩ K) := by
      unfold links
      refine sum_congr rfl fun X x => ?_
      symm
      refine sum_subset inter_subset_left fun Y y k => ?_
      split
      · rename_i z
        exact (k (mem_inter.mpr ⟨y,add_one x y a z⟩)).elim
      rfl
    rw [eq,links_symm]
    exact across (i:=i) fun _ x _ y e => different (mem_inter.mp y).1 (mem_inter.mp x).1 e.symm
  have h : links P Q = links (P \ C) Q + links (P ∩ C) Q := by
    rw [links_symm,links_symm (P \ C),links_symm (P ∩ C),← links_union _ (pieces P C).1,
      (pieces P C).2]
  have d : Disjoint (P ∩ C) (Q ∩ K) :=
    (separate A W i).1.mono inter_subset_left inter_subset_left
  have sub : P ∩ C ∪ Q ∩ K ⊆ A ∩ K := by
    intro X x
    rcases mem_union.mp x with z|z
    · obtain ⟨p,q⟩ := mem_inter.mp z
      obtain ⟨y,w⟩ := tile_mem.mp q
      exact mem_inter.mpr ⟨(mem_filter.mp p).1,tile_mem.mpr
        ⟨y,fun j v l => w j v (fun k => l (mem_insert.mpr (.inr k)))⟩⟩
    exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp z).1).1,(mem_inter.mp z).2⟩
  have g := card_le_card sub
  rw [card_union_of_disjoint d] at g
  have k : P ∩ C = A ∩ C := unchanged A W u n
  change links P Q + #(A ∩ C) ≤ #(P \ C) + #(A ∩ K)
  rw [k] at g
  omega

end Frankl.EdgeStability
