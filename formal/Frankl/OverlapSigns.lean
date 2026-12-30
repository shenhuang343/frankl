module

public import Frankl.OverlapCounts

/-!
# The central deficit forces all four subsets of the two tips
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {B L : Cells} {T Z : Row} {p q : Fin 4}

lemma on_spine (b : Stable core B) (n : centre B < 0 ∨ total B < 0) :
    (B ∩ low 2 3).Nonempty := by
  by_contra! h
  have a := without_spine b h
  have z : 0 ≤ gap B 2 3 := by simp [gap,h]
  unfold total at n
  omega

lemma central_deficit (b : Stable core B) (n : centre B < 0) :
    centre B = -1 ∧ middle ⊆ B ∧ spine ∉ B := by
  have g := force_required b (on_spine b (.inl n))
  have v : required ⊆ B ∩ high 0 1 := subset_inter g (by decide)
  have w : B ∩ low 0 1 ⊆ low 0 1 := inter_subset_right
  have i := card_le_card v
  have j := card_le_card w
  rw [required_three] at i
  rw [low_four.1] at j
  unfold centre gap at n
  have d : B ∩ high 0 1 = required :=
    (eq_of_subset_of_card_le v (by rw [required_three];omega)).symm
  have e : B ∩ low 0 1 = low 0 1 :=
    eq_of_subset_of_card_le w (by rw [low_four.1];omega)
  refine ⟨by unfold centre gap;omega,?_,?_⟩
  · have u : low 0 1 ⊆ B := e ▸ (show B ∩ low 0 1 ⊆ B from inter_subset_left)
    exact Subset.trans (show middle ⊆ required ∪ low 0 1 by decide) (union_subset g u)
  intro s
  have y := mem_inter.mpr ⟨s,show spine ∈ high 0 1 by decide⟩
  rw [d] at y
  exact (show spine ∉ required by decide) y

lemma ends_total (b : Stable core B) (t : ends ∈ B) : 0 ≤ total B := by
  have u : ∀ X ∈ B ∩ low 2 3, X ∪ {2,3} ∈ B := fun _ x => b.1 _ (mem_inter.mp x).1 _ t
  by_cases n : centre B < 0
  · obtain ⟨v,m,s⟩ := central_deficit b n
    have g : univ ∉ pushed B 2 3 := by
      intro z
      obtain ⟨X,x,e⟩ := mem_image.mp z
      have d : X = spine := (show ∀ Y ∈ low 2 3, Y ∪ {2,3} = univ → Y = spine
        by decide) _ (mem_inter.mp x).2 e
      exact s (d ▸ (mem_inter.mp x).1)
    have j := card_le_card (insert_subset (mem_inter.mpr
      ⟨m (show univ ∈ middle by decide),show univ ∈ high 2 3 by decide⟩) (push_sub u))
    rw [card_insert_of_notMem g,push_card] at j
    unfold total gap
    omega
  exact add_nonneg (by omega) (gap_nonnegative u)

lemma central_total (b : Stable core B) (n : centre B < 0) : 0 ≤ total B :=
  ends_total b ((central_deficit b n).2.1 (by decide))


end Frankl.TwoTriples
