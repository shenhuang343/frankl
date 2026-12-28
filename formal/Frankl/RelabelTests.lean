module

public import Frankl.PathTables

/-!
# Testing arbitrarily relabelled copies of the same finite system
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n l : ℕ}

def rename (e : Fin l ↪ α) (P : CubeFamily (Fin l)) := P.image (Finset.map e)

lemma rename_card (e : Fin l ↪ α) (P : CubeFamily (Fin l)) :
    #(rename e P) = #P := card_image_of_injective P (Finset.map_injective e)

lemma rename_mark (e : Fin l ↪ α) (P : CubeFamily (Fin l)) (i : Fin l) :
    mark (e i) (rename e P) = countMark P i := by
  rw [mark,rename,sum_image (Finset.map_injective e).injOn]
  simp only [mem_map']
  rw [show (∑ X ∈ P, if i ∈ X then (1:ℝ) else -1) = mark i P from rfl, mark_eq,countMark]
  push_cast
  rfl

lemma rename_closed (e : Fin l ↪ α) {P : CubeFamily (Fin l)} (k : Joined P) :
    Joined (rename e P) := by
  intro X x Y y
  obtain ⟨U,u,rfl⟩ := mem_image.mp x
  obtain ⟨V,v,rfl⟩ := mem_image.mp y
  exact mem_image.mpr ⟨_,k U u V v,map_union ..⟩

def points (e : Fin l ↪ α) := univ.map e

lemma rename_fit (e : Fin l ↪ α) (P : CubeFamily (Fin l)) : rename e P ⊆ (points e).powerset := by
  intro X x
  obtain ⟨Y,_,rfl⟩ := mem_image.mp x
  refine mem_powerset.mpr fun i h => ?_
  obtain ⟨j,_,rfl⟩ := mem_map.mp h
  exact mem_map.mpr ⟨j,mem_univ _,rfl⟩

lemma rename_list (e : Fin l ↪ α) (P : CubeFamily (Fin l)) (n : ℕ) :
    ListOn (points e) (rename e (unions P)) (fun w : Fin n => rename e (usual P w)) := by
  have f := usual_list P n
  refine ⟨rename_fit ..,rename_closed _ f.closed,
    mem_image.mpr ⟨∅,f.empty,by simp⟩,fun w => rename_fit ..,
    fun w => rename_closed _ (f.joins w),?_⟩
  exact fun w => image_mono _ (f.sub w)

lemma from_rows {L : Table n l} {P : CubeFamily (Fin l)} (p : reads L P)
    {ι : Type*} (I : Finset ι) (e : ι → Fin l ↪ α) :
    Matches I (fun i => points (e i)) (fun i => rename (e i) (unions P)) L
      (fun i w => rename (e i) (usual P w)) := by
  refine ⟨fun _ _ => rename_list .., fun _ _ => by simp [points],
    fun i _ => (rename_card ..).trans p.1,fun i _ w => (rename_card ..).trans (p.2.2 w).1,?_⟩
  intro i _ j h
  obtain ⟨z,_,rfl⟩ := mem_map.mp h
  exact ⟨z,by rw [rename_mark,p.2.1],fun w => by rw [rename_mark,(p.2.2 w).2]⟩

end Frankl.RepeatedBlocks
