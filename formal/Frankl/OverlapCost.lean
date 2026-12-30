module

public import Frankl.OverlapWings

/-!
# A nonnegative integer score and all its zero cases
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {B L : Cells} {T Z : Row} {p q : Fin 4}

theorem cost_classification (b : Stable core B) :
    0 ≤ cost B ∧ (cost B = 0 → B = ∅ ∨ B = middle ∨ B = wingL ∨ B = wingR) := by
  by_cases n : total B < 0
  · rcases total_deficit b n with rfl|rfl <;> simp [wing_rows.2.2.2.2.2.2.1,wing_rows.2.2.2.2.2.2.2]
  by_cases a : centre B < 0
  · obtain ⟨i,v,_⟩ := central_deficit b a
    have z := card_le_card v
    have u := centre_rows.1
    unfold cost
    exact ⟨by omega,fun _ => .inr (.inl (eq_of_subset_of_card_le v (by omega)).symm)⟩
  unfold cost
  exact ⟨by omega,fun _ => .inl (card_eq_zero.mp (by omega))⟩

theorem cost_zero (b : Stable core B) :
    cost B = 0 ↔ B = ∅ ∨ B = middle ∨ B = wingL ∨ B = wingR := by
  refine ⟨(cost_classification b).2,?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · decide
  · exact centre_rows.2.2.2
  · exact wing_rows.2.2.2.2.2.2.1
  exact wing_rows.2.2.2.2.2.2.2

lemma all_by_cross (l : ends.powerset ⊆ B) (r : spine.powerset ⊆ L) (T : Row) :
    ∃ X ∈ B, ∃ Y ∈ L, X ∪ Y = T := by
  refine ⟨T ∩ ends,l (mem_powerset.mpr inter_subset_right),
    T ∩ spine,r (mem_powerset.mpr inter_subset_right),?_⟩
  rw [← inter_union_distrib_left,show ends ∪ spine = univ by decide,inter_univ]

theorem both_signs (b : Stable core B) (l : Stable core L)
    (n : centre B < 0) (m : total L < 0) (T : Row) :
    ∃ X ∈ B, ∃ Y ∈ L, X ∪ Y = T := by
  have v := (central_deficit b n).2.1
  exact all_by_cross ((show ends.powerset ⊆ middle by decide).trans v)
    (by rcases total_deficit l m with rfl|rfl <;> decide) T


end Frankl.TwoTriples
