module

public import Frankl.NearSharedRows

/-!
# Verification of the packing hypotheses for two triples
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

theorem Small.packing (r : Small e H 1 Z) :
    Packing (outside e H)
      (masks (outside e H) (negative e H Z))
      (masks (outside e H) (group e H Z wingL))
      (masks (outside e H) (group e H Z wingR)) := by
  have d := r.lower
  have x : negative e H Z ⊆ needed e H Z := subset_union_left
  have y : group e H Z wingL ⊆ needed e H Z := subset_union_left.trans subset_union_right
  have z : group e H Z wingR ⊆ needed e H Z := subset_union_right.trans subset_union_right
  have a := r.mask_count x
  have b := r.mask_count y
  have c := r.mask_count z
  refine ⟨r.six,?_,?_,by omega,by omega,by omega,?_,?_,?_,?_⟩
  · rw [← mask_union,← mask_union]
    intro i h
    obtain ⟨D,u,v⟩ := used_iff.mp h
    obtain ⟨X,_,rfl⟩ := mem_image.mp u
    exact (mem_sdiff.mp v).1
  · rw [← mask_union,← mask_union]
    exact r.tiny
  · intro h
    rw [b,c]
    exact r.balanced (by omega)
  · rw [← mask_union]
    exact r.apart x subset_union_right (r.crosses.1.combine r.crosses.2.1)
  · exact r.apart y z r.crosses.2.2
  intro i u
  rw [← mask_union,← mask_union]
  exact r.excludes u

lemma Small.four (r : Small e H 1 Z) : 4 ≤ #(occupied e H Z) := r.packing.four

lemma Small.exact_six (r : Small e H 1 Z) : #(outside e H) = 6 := by
  have a := r.six
  by_contra h
  have y : masks (outside e H) (negative e H Z) ⊆ (outside e H).powersetCard 1 := by
    intro U u
    obtain ⟨X,x,rfl⟩ := mem_image.mp u
    have v : X ∈ needed e H Z := mem_union_left _ x
    have l := r.width r.only v
    have f := card_pos.mpr (r.spread v)
    refine mem_powersetCard.mpr ⟨sdiff_subset,?_⟩
    rw [card_sdiff_of_subset (r.tags v).1] at f ⊢
    omega
  have z := card_le_card y
  rw [card_powersetCard,Nat.choose_one_right] at z
  have b := r.packing.many
  omega


end Frankl.NearOverlap
