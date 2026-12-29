module

public import Frankl.TwinRemainder

/-!
# The internal families possible when no marked column is a strict majority
-/

@[expose] public section
namespace Frankl.EqualFaces
open Finset LocalWeights StopEvents Classes SingleFace DenseFC SharpFC FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def free (V : Finset α) (H : CubeFamily α) := V.filter (fun i => ({i} : Finset α) ∈ H)
def rest (V : Finset α) (H : CubeFamily α) := V \ free V H

lemma free_sub (V : Finset α) (H : CubeFamily α) : free V H ⊆ V := filter_subset ..

lemma no_single (V : Finset α) (H : CubeFamily α) : NoSingle (rest V H) H :=
  fun _ h s => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,s⟩)

lemma free_delete (c : Joined H) (r : AtMostHalf V H) (X) (x : X ∈ H) : X \ free V H ∈ H :=
  erase_finset c r (free_sub V H) (fun _ i => (mem_filter.mp i).2) X x

theorem free_product (c : Joined H) (r : AtMostHalf V H)
    (x : X ∈ H) (v : Y ⊆ free V H) : (X \ free V H) ∪ Y ∈ H :=
  (independent c (r.mono (free_sub V H)) (fun _ i => (mem_filter.mp i).2)
    (free_delete c r _ x) v).2

lemma must_have_empty (n : 2 ≤ #V) (d : Dense V H)
    (c : Joined H) (r : AtMostHalf V H) : ∅ ∈ H := by
  by_contra e
  have u : H ⊆ unions H := (subset_insert ..).trans (includes H)
  have b : #(H ∩ V.powerset) ≤ #(unions H ∩ V.powerset) :=
    card_le_card (subset_inter (inter_subset_left.trans u) inter_subset_right)
  have a : 5*2^#V ≤ 18*#(unions H ∩ V.powerset) := d.trans (Nat.mul_le_mul_left _ b)
  obtain ⟨i,hi,w⟩ := SharpFC.strict n a c Subset.rfl e
  exact w.not_ge (r _ hi)

theorem restricted_size (n : 2 ≤ #V) (d : Dense V H)
    (c : Joined H) (r : AtMostHalf V H) :
    #(rest V H) ≤ 1 ∨ (#(rest V H) = 2 ∧ rest V H ∈ H) :=
  residual (no_single V H) (Dense.drop d (free_sub V H) (free_delete c r))
    c (must_have_empty n d c r) (r.mono sdiff_subset)

/-- In the marked cube the only defects are one absent column or two columns
which always occur together. The free columns vary independently in all fibres. -/
theorem internal_iff (n : 2 ≤ #V) (d : Dense V H)
    (c : Joined H) (r : AtMostHalf V H) (s : X ⊆ V) :
    X ∈ H ↔ X ⊆ free V H ∨ (#(rest V H) = 2 ∧ rest V H ⊆ X) := by
  have t := restricted_size n d c r
  constructor
  · intro x
    by_cases f : X ⊆ free V H
    · exact Or.inl f
    have l : 2 ≤ #(X \ free V H) :=
      large_row (no_single V H) (free_delete c r _ x) (sdiff_subset_sdiff s Subset.rfl)
        (fun a => f (sdiff_eq_empty_iff_subset.mp a))
    have u : X \ free V H ⊆ rest V H := sdiff_subset_sdiff s Subset.rfl
    have a := card_le_card u
    right
    have e := eq_of_subset_of_card_le u (by rcases t with q|q <;> omega)
    exact ⟨by rcases t with q|q <;> omega,e ▸ sdiff_subset⟩
  rintro (u|⟨a,b⟩)
  · simpa using free_product c r (must_have_empty n d c r) u
  have z : rest V H ∈ H := by rcases t with q|q; omega; exact q.2
  have m : X \ free V H = rest V H := Subset.antisymm (sdiff_subset_sdiff s Subset.rfl)
    (fun i hi => mem_sdiff.mpr ⟨b hi,(mem_sdiff.mp hi).2⟩)
  have k : X ∩ free V H ∈ H := by
    simpa using free_product c r (must_have_empty n d c r) (inter_subset_right (s₁:=X))
  have e := c _ z _ k
  rwa [← m,sdiff_union_inter] at e

end Frankl.EqualFaces
