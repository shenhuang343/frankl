module

public import Frankl.NearUsed

/-!
# A shared omission forces the full section missing just that column
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

structure Small (e : Fin 4 ↪ α) (H : CubeFamily α) (k : ℕ) (Z : Finset α) : Prop
    extends Problem e H k Z where
  only : OnlyTwo e H
  six : #(outside e H) ≤ 6

def intersect_full (e : Fin 4 ↪ α) (H : CubeFamily α) (A C : CubeFamily α) :=
  ∀ X ∈ A, ∀ Y ∈ C, part e H (outside e H \ (X ∩ Y)) = cube

lemma Small.tiny (r : Small e H k Z) :
    Few (masks (outside e H) (needed e H Z)) := by
  constructor
  · intro T t
    obtain ⟨X,x,rfl⟩ := mem_image.mp t
    exact r.spread x
  intro T t
  obtain ⟨X,x,rfl⟩ := mem_image.mp t
  rw [card_sdiff_of_subset (r.tags x).1]
  have u := r.width r.only x
  have v := r.six
  omega

lemma Small.not_full (r : Small e H k Z) (x : X ∈ masks (outside e H) (needed e H Z)) :
    part e H (outside e H \ X) ≠ cube := by
  obtain ⟨Y,y,rfl⟩ := mem_image.mp x
  rw [Finset.sdiff_sdiff_eq_self (r.tags y).1]
  exact (r.tags y).2

lemma Small.cross (r : Small e H k Z) (a : A ⊆ needed e H Z) (b : C ⊆ needed e H Z)
    (w : Cross e H A C) : intersect_full e H (masks (outside e H) A) (masks (outside e H) C) := by
  intro X x Y y
  obtain ⟨T,t,rfl⟩ := mem_image.mp x
  obtain ⟨D,d,rfl⟩ := mem_image.mp y
  have f : (outside e H \ T) ∩ (outside e H \ D) = outside e H \ (T ∪ D) := by
    ext
    simp
    tauto
  rw [f,Finset.sdiff_sdiff_eq_self (union_subset (r.tags (a t)).1 (r.tags (b d)).1)]
  exact w _ t _ d

lemma Small.apart (r : Small e H k Z) (a : A ⊆ needed e H Z) (b : C ⊆ needed e H Z)
    (w : Cross e H A C) : Disjoint (masks (outside e H) A) (masks (outside e H) C) := by
  refine disjoint_left.mpr fun X x y => ?_
  have z := r.cross a b w X x X y
  rw [inter_self] at z
  exact r.not_full (image_mono _ a x) z


end Frankl.NearOverlap
