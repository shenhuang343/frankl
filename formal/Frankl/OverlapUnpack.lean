module

public import Frankl.OverlapPack

/-!
# Recovering every section of the constructed family
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

omit [DecidableEq α] in
lemma map_fit (T : Row) (e : Fin 4 ↪ α) : T.map e ⊆ points e :=
  map_subset_map.mpr (subset_univ _)

lemma outer (h : Disjoint X (points e)) (T : Row) :
    (X ∪ T.map e) \ points e = X := by
  rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint h,sdiff_eq_empty_iff_subset.mpr (map_fit ..),
    union_empty]

lemma inner (h : Disjoint X (points e)) (T : Row) :
    (X ∪ T.map e) ∩ points e = T.map e := by
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp h,
    inter_eq_left.mpr (map_fit ..),empty_union]

lemma from_part (w : T ∈ part e H X) : X ∪ T.map e ∈ H := by
  obtain ⟨Y,y,a,b⟩ := mem_fibre.mp (mem_part.mp w)
  rw [← a,← b,sdiff_union_inter]
  exact y

lemma to_part (h : Disjoint X (points e)) (w : X ∪ T.map e ∈ H) :
    T ∈ part e H X := mem_part.mpr (mem_fibre.mpr ⟨_,w,outer h T,inner h T⟩)

lemma split_member (e : Fin 4 ↪ α) (x : X ∈ H) :
    ∃ Y ∈ tags e H, ∃ T ∈ part e H Y, Y ∪ T.map e = X := by
  have v := mem_image_of_mem (fun U => U \ points e) x
  have d := undo_map (show X ∩ points e ⊆ points e from inter_subset_right)
  exact ⟨_,v,_,mem_part.mpr (mem_fibre.mpr ⟨_,x,rfl,d.symm⟩),
    by rw [d,sdiff_union_inter]⟩

lemma Layout.unpack (r : Layout Z g k) (s : Disjoint Z (points e))
    (v : (X,B) ∈ blocks Z g) : part e (pack e Z g) X = B := by
  apply Subset.antisymm
  · intro T t
    obtain ⟨U,L,w,D,d,a⟩ := mem_pack.mp (from_part t)
    have h := s.mono_left (r.sub w)
    have j := s.mono_left (r.sub v)
    have u : U = X := by rw [← outer h D,a,outer j]
    subst U
    have y : D = T := Finset.map_injective e (by rw [← inner h D,a,inner j])
    rwa [← y,r.unique v w]
  intro T t
  exact to_part (s.mono_left (r.sub v)) (mem_pack.mpr ⟨_,_,v,_,t,rfl⟩)

lemma Layout.exists_block (r : Layout Z g k) (s : Disjoint Z (points e))
    (v : X ∈ tags e (pack e Z g)) : ∃ B, (X,B) ∈ blocks Z g := by
  obtain ⟨W,w,f⟩ := mem_image.mp v
  obtain ⟨Y,L,y,T,_,rfl⟩ := mem_pack.mp w
  rw [outer (s.mono_left (r.sub y))] at f
  exact ⟨L,f ▸ y⟩


end Frankl.TwoTriples
