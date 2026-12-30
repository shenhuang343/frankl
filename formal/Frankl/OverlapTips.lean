module

public import Frankl.OverlapSigns

/-!
# A negative total forces all subsets of the common pair
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {B L : Cells} {T Z : Row} {p q : Fin 4}

lemma few_pairs (b : Stable core B) (t : ({p,q} : Row) ∉ B)
    (u : L = {∅,{p},{q},{p,q}}) :
    #(B ∩ L) ≤ 2 := by
  rw [u]
  by_cases z : ({p} : Row) ∈ B
  · have w : ({q} : Row) ∉ B := fun x => t (by simpa using b.1 _ z _ x)
    suffices B ∩ {∅,{p},{q},{p,q}} ⊆ {∅,{p}} from
      (card_le_card this).trans (by simp)
    intro X x
    obtain ⟨a,h⟩ := mem_inter.mp x
    simp only [mem_insert,mem_singleton] at h ⊢
    rcases h with rfl|rfl|rfl|rfl <;> tauto
  suffices B ∩ {∅,{p},{q},{p,q}} ⊆ {∅,{q}} from
    (card_le_card this).trans (by simp)
  intro X x
  obtain ⟨a,h⟩ := mem_inter.mp x
  simp only [mem_insert,mem_singleton] at h ⊢
  rcases h with rfl|rfl|rfl|rfl <;> tauto

lemma total_counts (b : Stable core B) (n : total B < 0) :
    low 2 3 ⊆ B ∧ #(B ∩ low 0 1) = 2 ∧ B ∩ high 2 3 = {univ} ∧ ends ∉ B := by
  have g := force_required b (on_spine b (.inr n))
  have t : ends ∉ B := fun x => (ends_total b x).not_gt n
  have j := few_pairs b (p:=2) (q:=3) t left_free
  have i := card_le_card (subset_inter g (show required ⊆ high 0 1 by decide))
  rw [required_three] at i
  have f : ({univ} : Cells) ⊆ B ∩ high 2 3 :=
    singleton_subset_iff.mpr (mem_inter.mpr ⟨g (by decide),by decide⟩)
  have l := card_le_card f
  rw [card_singleton] at l
  unfold total centre gap at n
  have s : spine ∈ B := by
    by_contra x
    have a := few_pairs b (p:=0) (q:=1) x right_free
    omega
  have r := card_le_card (subset_inter (insert_subset s g)
    (show insert spine required ⊆ high 0 1 by decide))
  rw [← above_left,full_four] at r
  have w : B ∩ low 2 3 ⊆ low 2 3 := inter_subset_right
  have k := card_le_card w
  rw [low_four.2] at k
  have e : B ∩ low 2 3 = low 2 3 :=
    eq_of_subset_of_card_le w (by rw [low_four.2];omega)
  exact ⟨e ▸ (show B ∩ low 2 3 ⊆ B from inter_subset_left),by omega,
    (eq_of_subset_of_card_le f (by rw [card_singleton];omega)).symm,t⟩


end Frankl.TwoTriples
