module

public import Frankl.ExteriorSplit

/-!
# Projecting the tags of one group without losing any row
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

def project (U : Finset α) (A : CubeFamily α) := A.image (fun X => X ∩ U)

lemma projected_fit (U : Finset α) (A : CubeFamily α) : project U A ⊆ U.powerset := by
  intro Y y
  obtain ⟨X,_,rfl⟩ := mem_image.mp y
  exact mem_powerset.mpr inter_subset_right

lemma projected_closed (c : Joined A) (U : Finset α) : Joined (project U A) := by
  intro X x Y y
  obtain ⟨R,r,rfl⟩ := mem_image.mp x
  obtain ⟨T,t,rfl⟩ := mem_image.mp y
  exact mem_image.mpr ⟨_,c _ r _ t,union_inter_distrib_right ..⟩

lemma projected_holes (f : Set.InjOn (fun X => X ∩ U) ↑A) (v : i ∈ U) :
    holes (project U A) i = holes A i := by
  unfold holes
  have a : (project U A).filter (i ∉ ·) = (A.filter (i ∉ ·)).image (fun X => X ∩ U) := by
    ext X
    simp only [project,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨Y,y,rfl⟩,w⟩
      exact ⟨Y,⟨y,fun k => w (mem_inter.mpr ⟨k,v⟩)⟩,rfl⟩
    rintro ⟨Y,⟨y,w⟩,rfl⟩
    exact ⟨⟨Y,y,rfl⟩,fun k => w (mem_inter.mp k).1⟩
  rw [a,card_image_of_injOn (f.mono (coe_subset.mpr (filter_subset ..)))]

lemma include_top (r : Valid Z A) : Joined (insert Z A) := by
  intro X x Y y
  rcases mem_insert.mp x with rfl|x
  · have h : Y ⊆ X := by
      rcases mem_insert.mp y with rfl|v
      · exact Subset.rfl
      exact r.fit _ v
    rw [union_eq_left.mpr h]
    exact mem_insert_self ..
  rcases mem_insert.mp y with h|y
  · rw [h,union_eq_right.mpr (r.fit X x)]
    exact mem_insert_self ..
  exact mem_insert.mpr (r.joins X x Y y)

lemma tag_inj (r : Varies Z U A) : Set.InjOn (fun X => X ∩ U) ↑(insert Z A) := by
  have a (X) (x : X ∈ insert Z A) : X \ U = Z \ U := by
    rcases mem_insert.mp x with h|h
    · rw [h]
    refine Subset.antisymm (sdiff_subset_sdiff (r.fit X h) Subset.rfl) ?_
    exact fun _ v => mem_sdiff.mpr ⟨r.common X h v,(mem_sdiff.mp v).2⟩
  intro X x Y y h
  change X ∩ U = Y ∩ U at h
  exact (sdiff_union_inter X U).symm.trans (by rw [a X x,← a Y y,h,sdiff_union_inter])

lemma tag_holes (r : Varies Z U A) (s : U ⊆ Z) (v : i ∈ U) :
    holes (project U (insert Z A)) i = holes A i := by
  rw [projected_holes (tag_inj r) v,holes,filter_insert]
  simp [s v,holes]

lemma tag_card (r : Varies Z U A) : #(project U (insert Z A)) = #A+1 := by
  rw [project,card_image_of_injOn (tag_inj r),card_insert_of_notMem r.upper]


end Frankl.Exterior
