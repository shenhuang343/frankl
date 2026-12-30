module

public import Frankl.NearTip

/-!
# The full-tip projection at zero total bias
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

lemma axis_ends (c : Stable core B) (v : B.Nonempty) (t : total B = 0)
    (n : centre B ≤ 0) : ends ∈ B := by
  have g := force_required c (on_axis c v t)
  have z := card_le_card (subset_inter g (show required ⊆ high 0 1 by decide))
  rw [required_three] at z
  by_contra h
  have j := few_pairs c (p:=2) (q:=3) h left_free
  unfold centre gap at n
  omega

lemma axis_push (c : Stable core B) (v : B.Nonempty) (t : total B = 0)
    (n : centre B ≤ 0) :
    low 0 1 ⊆ B ∧ B ∩ high 2 3 ⊆ insert univ (pushed B 2 3) := by
  have g := force_required c (on_axis c v t)
  have s := axis_ends c v t n
  have a : pushed B 2 3 ⊆ B ∩ high 2 3 :=
    push_sub fun _ x => c.1 _ (mem_inter.mp x).1 _ s
  have d := insert_subset (mem_inter.mpr
    ⟨g (show univ ∈ required by decide),show univ ∈ high 2 3 by decide⟩) a
  rcases n.eq_or_lt with z|z
  · have r : pushed B 2 3 = B ∩ high 2 3 := by
      refine eq_of_subset_of_card_le a ?_
      rw [push_card]
      unfold total gap at t
      omega
    have f : spine ∈ B := by
      have j : univ ∈ pushed B 2 3 := by
        rw [r]
        exact mem_inter.mpr ⟨g (by decide),by decide⟩
      obtain ⟨X,x,e⟩ := mem_image.mp j
      have y := (show ∀ Y ∈ low 2 3, Y ∪ {2,3} = univ → Y = spine
        by decide) _ (mem_inter.mp x).2 e
      exact y ▸ (mem_inter.mp x).1
    have j := card_le_card (subset_inter (insert_subset f g)
      (show insert spine required ⊆ high 0 1 by decide))
    rw [← above_left,full_four] at j
    have w : B ∩ low 0 1 = low 0 1 := by
      refine eq_of_subset_of_card_le inter_subset_right ?_
      rw [low_four.1]
      unfold centre gap at z
      omega
    exact ⟨w ▸ (show B ∩ low 0 1 ⊆ B from inter_subset_left),
      by rw [r];exact subset_insert ..⟩
  obtain ⟨y,m,h⟩ := central_deficit c z
  have f : univ ∉ pushed B 2 3 := by
    intro u
    obtain ⟨X,x,e⟩ := mem_image.mp u
    have j := (show ∀ Y ∈ low 2 3, Y ∪ {2,3} = univ → Y = spine
      by decide) _ (mem_inter.mp x).2 e
    exact h (j ▸ (mem_inter.mp x).1)
  have u := eq_of_subset_of_card_le d (by
    rw [card_insert_of_notMem f,push_card]
    unfold total gap at t
    omega)
  exact ⟨(show low 0 1 ⊆ middle by decide).trans m,u.symm.subset⟩


end Frankl.NearOverlap
