module

public import Frankl.OverlapCross
public import Mathlib.Data.Nat.Log

/-!
# The omitted outside labels are disjoint across the three groups
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

def absent (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) (B : Cells) :=
  (group e H Z B).biUnion (fun X => Z \ X)

lemma absent_sub (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) (B : Cells) :
    absent e H Z B ⊆ Z := by
  intro i h
  obtain ⟨_,_,x⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp x).1

lemma absent_of_group (x : X ∈ group e H Z B) : Z \ X ⊆ absent e H Z B :=
  fun _ h => mem_biUnion.mpr ⟨X,x,h⟩

theorem Pattern.disjoint (r : Pattern e H Z) (c : Joined H) (d : B ≠ L) :
    Disjoint (absent e H Z B) (absent e H Z L) := by
  refine disjoint_left.mpr fun i u v => ?_
  obtain ⟨X,x,w⟩ := mem_biUnion.mp u
  obtain ⟨Y,y,l⟩ := mem_biUnion.mp v
  obtain ⟨t,b⟩ := mem_sdiff.mp w
  rw [← r.cross c x y d,mem_union] at t
  exact (mem_sdiff.mp l).2 (t.resolve_left b)

lemma Extremal.below (r : Extremal e H k) (p : part e H Z = cube) (x : X ∈ group e H Z B) :
    X ⊆ Z := r.top p (group_live x).2.2

lemma Extremal.gap (r : Extremal e H k) (p : part e H Z = cube) (x : X ∈ group e H Z B) :
    Z \ X ≠ ∅ := fun h =>
  (group_live x).1 (Subset.antisymm (r.below p x) (sdiff_eq_empty_iff_subset.mp h))

theorem Extremal.capacity (r : Extremal e H k) (p : part e H Z = cube) (B : Cells) :
    #(group e H Z B) + 1 ≤ 2^#(absent e H Z B) := by
  let M := (group e H Z B).image (fun X => Z \ X)
  have t : ∅ ∉ M := by
    intro x
    obtain ⟨_,y,v⟩ := mem_image.mp x
    exact r.gap p y v
  have v : insert ∅ M ⊆ (absent e H Z B).powerset := by
    refine insert_subset (mem_powerset.mpr (empty_subset _)) ?_
    intro X x
    obtain ⟨_,y,rfl⟩ := mem_image.mp x
    exact mem_powerset.mpr (absent_of_group y)
  have s : #M = #(group e H Z B) := by
    apply card_image_of_injOn
    intro X x Y y u
    have w := congrArg (fun D => Z \ D) u
    simpa only [Finset.sdiff_sdiff_eq_self (r.below p x),
      Finset.sdiff_sdiff_eq_self (r.below p y)] using w
  simpa only [card_insert_of_notMem t,s,card_powerset] using card_le_card v


end Frankl.TwoTriples
