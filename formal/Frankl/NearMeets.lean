module

public import Frankl.NearBalance

/-!
# Cross-unions of the three required groups
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

lemma Problem.cross_tip (r : Problem e H k Z) (x : X ∈ negative e H Z)
    (y : Y ∈ group e H Z B) (b : total B < 0) : part e H (X ∪ Y) = cube :=
  whole_part r.closed (exact_in r.base) (mem_negative.mp x).2 (by rwa [group_eq y])

lemma wing_cross (c : Joined H) (x : X ∈ group e H Z wingL)
    (y : Y ∈ group e H Z wingR) : part e H (X ∪ Y) = cube := by
  refine Subset.antisymm (fun T _ => in_cube T) fun T _ => ?_
  have f : T ∩ left ∈ part e H X := by
    rw [group_eq x]
    exact mem_union_right _ (mem_powerset.mpr inter_subset_right)
  have d : T ∩ right ∈ part e H Y := by
    rw [group_eq y]
    exact mem_union_right _ (mem_powerset.mpr inter_subset_right)
  have h := part_join c f d
  rwa [← inter_union_distrib_left,show left ∪ right = univ by decide,inter_univ] at h

def Cross (e : Fin 4 ↪ α) (H : CubeFamily α) (A C : CubeFamily α) :=
  ∀ X ∈ A, ∀ Y ∈ C, part e H (X ∪ Y) = cube

lemma Cross.symm (h : Cross e H A C) : Cross e H C A :=
  fun X x Y y => by rw [union_comm];exact h _ y _ x

lemma Problem.crosses (r : Problem e H k Z) :
    Cross e H (negative e H Z) (group e H Z wingL) ∧
    Cross e H (negative e H Z) (group e H Z wingR) ∧
    Cross e H (group e H Z wingL) (group e H Z wingR) :=
  ⟨fun _ x _ y => r.cross_tip x y (by decide),
   fun _ x _ y => r.cross_tip x y (by decide),
   fun _ x _ y => wing_cross r.closed x y⟩

lemma Problem.unique (r : Problem e H k Z) (n : #H < 98 + 55*k)
    (p : part e H X = cube) : X = Z := by
  by_contra h
  have v := r.paid (mem_others.mpr ⟨h,cube_nonempty r.base p,cube_active p⟩)
  rw [p,all_rows.2.2.2] at v
  exact (r.near n).1.not_ge v

lemma Problem.meet (r : Problem e H k Z) (n : #H < 98 + 55*k)
    (h : Cross e H A C) : Meet Z A C := fun _ x _ y => r.unique n (h _ x _ y)


end Frankl.NearOverlap
