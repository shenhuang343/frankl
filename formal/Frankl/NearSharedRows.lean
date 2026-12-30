module

public import Frankl.NearOmissions

/-!
# Moving from a common point in the masks to a compulsory outside tag
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

def occupied (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :=
  shared (masks (outside e H) (negative e H Z))
    (masks (outside e H) (group e H Z wingL)) (masks (outside e H) (group e H Z wingR))

lemma Small.shared_full (r : Small e H k Z) (a : A ⊆ needed e H Z) (b : C ⊆ needed e H Z)
    (w : Cross e H A C) (m : i ∈ used (masks (outside e H) A) ∩ used (masks (outside e H) C)) :
    i ∈ outside e H ∧ part e H (outside e H \ {i}) = cube := by
  obtain ⟨X,x,t⟩ := used_iff.mp (mem_inter.mp m).1
  obtain ⟨Y,y,u⟩ := used_iff.mp (mem_inter.mp m).2
  have v : X ∈ masks (outside e H) (needed e H Z) := image_mono _ a x
  have j := r.cross a b w _ x _ y
  have d : X ∩ Y ≠ X := fun h => r.not_full v (by rwa [h] at j)
  have s := r.tiny.small _ v
  have l : #(X ∩ Y) ≤ 1 := by
    by_contra! z
    exact d (eq_of_subset_of_card_le inter_subset_left (by omega))
  have f : ({i} : Finset α) = X ∩ Y := eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨t,u⟩)) (by rw [card_singleton];exact l)
  have g : X ⊆ outside e H := by
    obtain ⟨R,_,rfl⟩ := mem_image.mp x
    exact sdiff_subset
  exact ⟨g t,by rwa [f]⟩

theorem Small.full (r : Small e H k Z) (x : i ∈ occupied e H Z) :
    i ∈ outside e H ∧ part e H (outside e H \ {i}) = cube := by
  rcases mem_union.mp x with a|b
  · rw [← mask_union] at a
    exact r.shared_full subset_union_left subset_union_right
      (r.crosses.1.combine r.crosses.2.1) a
  exact r.shared_full (subset_union_left.trans subset_union_right)
    (subset_union_right.trans subset_union_right) r.crosses.2.2 b

lemma Small.excludes (r : Small e H k Z) (x : i ∈ occupied e H Z) :
    {i} ∉ masks (outside e H) (needed e H Z) := fun h => r.not_full h (r.full x).2


end Frankl.NearOverlap
