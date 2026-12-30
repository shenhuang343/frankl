module

public import Frankl.OverlapBlocks

/-!
# Assembling a union-closed family from external data
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

lemma Layout.closure (r : Layout Z g k) (v : (X,B) ∈ blocks Z g)
    (w : (Y,L) ∈ blocks Z g) : ∃ Q, (X ∪ Y,Q) ∈ blocks Z g := by
  have a := r.sub v
  have b := r.sub w
  rcases mem_blocks.mp v with ⟨d,_⟩|⟨d,_⟩|⟨u,x⟩
  · rw [d,empty_union]
    exact ⟨_,w⟩
  · rw [d,union_eq_left.mpr b]
    exact ⟨_,top_block ..⟩
  rcases mem_blocks.mp w with ⟨d,_⟩|⟨d,_⟩|⟨l,y⟩
  · rw [d,union_empty]
    exact ⟨_,v⟩
  · rw [d,union_eq_right.mpr a]
    exact ⟨_,top_block ..⟩
  by_cases z : B = L
  · subst L
    rcases (r.valid B u).joins X x Y y with j|j
    · rw [j]
      exact ⟨_,top_block ..⟩
    exact ⟨_,regular_block Z u j⟩
  rw [r.meet B L u l z X x Y y]
  exact ⟨_,top_block ..⟩

def pack (e : Fin 4 ↪ α) (Z : Finset α) (g : Cells → CubeFamily α) :=
  (blocks Z g).biUnion fun t => t.2.image fun R => t.1 ∪ R.map e

lemma mem_pack : W ∈ pack e Z g ↔
    ∃ X B, (X,B) ∈ blocks Z g ∧ ∃ T ∈ B, X ∪ T.map e = W := by
  simp only [pack,mem_biUnion,mem_image,Prod.exists]

theorem Layout.joined (r : Layout Z g k) (e : Fin 4 ↪ α) : Joined (pack e Z g) := by
  intro M m N n
  obtain ⟨X,B,v,T,t,rfl⟩ := mem_pack.mp m
  obtain ⟨Y,L,w,D,d,rfl⟩ := mem_pack.mp n
  obtain ⟨Q,q⟩ := r.closure v w
  have a := r.mono v q subset_union_left
  have b := r.mono w q subset_union_right
  refine mem_pack.mpr ⟨_,_,q,_,block_joined q _ (a t) _ (b d),?_⟩
  rw [map_union]
  ac_rfl


end Frankl.TwoTriples
