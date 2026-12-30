module

public import Frankl.OverlapCost

/-!
# Splitting an arbitrary family into four-column sections
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

def tags (e : Fin 4 ↪ α) (H : CubeFamily α) := H.image (fun X => X \ points e)
def part (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) : Cells :=
  cube.filter (fun T => T.map e ∈ fibre H (points e) Z)

lemma mem_part : T ∈ part e H Z ↔ T.map e ∈ fibre H (points e) Z := by
  simp only [part,mem_filter,in_cube,true_and]

lemma mem_relabel : T.map e ∈ rename e B ↔ T ∈ B := by
  simp [rename,(Finset.map_injective e).eq_iff]

omit [DecidableEq α] in
lemma mem_points (e : Fin 4 ↪ α) (t : Fin 4) : e t ∈ points e :=
  mem_map.mpr ⟨t,mem_univ _,rfl⟩

omit [DecidableEq α] in
lemma four_points (e : Fin 4 ↪ α) : #(points e) = 4 := by simp [points]

lemma undo_map (u : X ⊆ points e) : (univ.filter (fun t => e t ∈ X)).map e = X := by
  ext i
  constructor
  · intro v
    obtain ⟨t,d,rfl⟩ := mem_map.mp v
    exact (mem_filter.mp d).2
  intro v
  obtain ⟨t,d,rfl⟩ := mem_map.mp (u v)
  exact mem_map.mpr ⟨t,mem_filter.mpr ⟨d,v⟩,rfl⟩

lemma remap (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :
    rename e (part e H Z) = fibre H (points e) Z := by
  apply Subset.antisymm
  · intro X x
    obtain ⟨Y,y,rfl⟩ := mem_image.mp x
    exact mem_part.mp y
  intro X x
  have d := undo_map (mem_powerset.mp (fibre_internal x))
  exact mem_image.mpr ⟨_,mem_part.mpr (by rwa [d]),d⟩

lemma part_empty (e : Fin 4 ↪ α) (H : CubeFamily α) :
    rename e (part e H ∅) = H ∩ (points e).powerset := by rw [remap,EqualFaces.inside]

lemma exact_part : part e H ∅ = B ↔ H ∩ (points e).powerset = rename e B := by
  rw [← part_empty]
  constructor
  · intro x
    rw [x]
  intro x
  ext T
  rw [← mem_relabel (e:=e),x,mem_relabel]

lemma part_join (c : Joined H) (x : T ∈ part e H X) (y : D ∈ part e H Y) :
    T ∪ D ∈ part e H (X ∪ Y) := by
  obtain ⟨U,u,d,m⟩ := mem_fibre.mp (mem_part.mp x)
  obtain ⟨V,v,h,k⟩ := mem_fibre.mp (mem_part.mp y)
  exact mem_part.mpr (mem_fibre.mpr ⟨_,c U u V v,by rw [union_sdiff_distrib,d,h],
    by rw [map_union,union_inter_distrib_right,m,k]⟩)

lemma part_stable (c : Joined H) (s : rename e core ⊆ H) (Z : Finset α) :
    Stable core (part e H Z) := by
  have d := fibre_stable (Z:=Z) c s (rename_fit ..)
  constructor
  · intro T x D y
    simpa only [union_self] using part_join c x y
  intro T x D y
  rw [mem_part,map_union]
  exact d.2 _ (mem_part.mp x) _ (mem_relabel.mpr y)


end Frankl.TwoTriples
