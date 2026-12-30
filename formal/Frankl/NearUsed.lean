module

public import Frankl.NearOnly

/-!
# The required exterior tags omit at least one column
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

lemma Cross.combine (x : Cross e H A P) (y : Cross e H A Q) : Cross e H A (P ∪ Q) :=
  fun _ t _ v => (mem_union.mp v).elim (x _ t _) (y _ t _)

lemma Cross.spread (z : Cross e H A C) (k : ∀ X ∈ A, X ⊆ outside e H ∧ part e H X ≠ cube)
    (h : ∀ X ∈ C, X ⊆ outside e H) (d : C.Nonempty) (x : X ∈ A) :
    (outside e H \ X).Nonempty := by
  obtain ⟨Y,y⟩ := d
  by_contra! v
  have u := z X x Y y
  rw [union_eq_left.mpr ((h _ y).trans (sdiff_eq_empty_iff_subset.mp v))] at u
  exact (k _ x).2 u

lemma Problem.tags (r : Problem e H k Z) (v : X ∈ needed e H Z) :
    X ⊆ outside e H ∧ part e H X ≠ cube :=
  ⟨tag_outside (mem_others.mp (r.section v).1).2.2,(r.section v).2.2⟩

lemma Problem.spread (r : Problem e H k Z) (v : X ∈ needed e H Z) :
    (outside e H \ X).Nonempty := by
  have f := r.crosses.1.combine r.crosses.2.1
  have d := r.lower
  have t : (group e H Z wingL ∪ group e H Z wingR).Nonempty := by
    by_contra! w
    obtain ⟨i,j⟩ := union_eq_empty.mp w
    rw [i,j,card_empty] at d
    omega
  rcases mem_union.mp v with x|x
  · exact f.spread (fun _ y => r.tags (mem_union_left _ y))
      (fun _ y => (r.tags (mem_union_right _ y)).1) t x
  exact f.symm.spread (fun _ y => r.tags (mem_union_right _ y))
    (fun _ y => (r.tags (mem_union_left _ y)).1) (card_pos.mp (by omega)) x

def masks (S : Finset α) (A : CubeFamily α) := A.image (fun X => S \ X)

lemma mask_union (S : Finset α) (A C : CubeFamily α) :
    masks S (A ∪ C) = masks S A ∪ masks S C := image_union ..

lemma Problem.mask_count (r : Problem e H k Z) (w : A ⊆ needed e H Z) :
    #(masks (outside e H) A) = #A := by
  apply card_image_of_injOn
  intro X x Y y a
  simpa only [Finset.sdiff_sdiff_eq_self (r.tags (w x)).1,Finset.sdiff_sdiff_eq_self (r.tags (w y)).1]
    using congrArg (fun D => outside e H \ D) a


end Frankl.NearOverlap
