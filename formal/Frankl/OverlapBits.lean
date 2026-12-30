module

public import Frankl.OverlapSupport

/-!
# Necessary number of fresh columns for equality
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

def fresh (k : ℕ) := Nat.clog 2 (5*k+7) + 2*Nat.clog 2 (k+2)

lemma tag_disjoint (v : X ∈ tags e H) : Disjoint X (points e) := by
  obtain ⟨Y,_,rfl⟩ := mem_image.mp v
  exact sdiff_disjoint

def outside (e : Fin 4 ↪ α) (H : CubeFamily α) := H.biUnion id \ points e

lemma tag_outside (v : X ∈ tags e H) : X ⊆ outside e H := by
  obtain ⟨Y,y,rfl⟩ := mem_image.mp v
  intro i h
  obtain ⟨u,w⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨Y,y,u⟩,w⟩

lemma Extremal.actual (r : Extremal e H k) (p : part e H Z = cube) : outside e H = Z := by
  refine Subset.antisymm ?_ (tag_outside (cube_active p))
  intro i h
  obtain ⟨u,w⟩ := mem_sdiff.mp h
  obtain ⟨Y,y,v⟩ := mem_biUnion.mp u
  exact r.top p (mem_image_of_mem (fun x => x \ points e) y) (mem_sdiff.mpr ⟨v,w⟩)

theorem Extremal.labels (r : Extremal e H k) : fresh k ≤ #(outside e H) := by
  obtain ⟨Z,p⟩ := r.full
  have n := r.count p
  have c (B : Cells) := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (r.capacity p B)
  have a := c middle
  have b := c wingL
  have d := c wingR
  rw [n.many,show 5*k+6+1=5*k+7 by omega] at a
  rw [n.lefts,show k+1+1=k+2 by omega] at b
  rw [n.rights,show k+1+1=k+2 by omega] at d
  have h := r.pattern p
  have v := card_le_card (union_subset (absent_sub e H Z middle)
    (union_subset (absent_sub e H Z wingL) (absent_sub e H Z wingR)))
  rw [card_union_of_disjoint (disjoint_union_right.mpr
    ⟨h.disjoint r.closed (by decide),h.disjoint r.closed (by decide)⟩),
    card_union_of_disjoint (h.disjoint r.closed (by decide))] at v
  rw [r.actual p,fresh]
  omega

lemma fresh_zero : fresh 0 = 5 := by decide +kernel
lemma fresh_first : fresh 1 = 8 := by decide +kernel


end Frankl.TwoTriples
