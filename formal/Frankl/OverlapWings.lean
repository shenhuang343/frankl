module

public import Frankl.OverlapTips

/-!
# The only local families with negative total bias
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {B L : Cells} {T Z : Row} {p q : Fin 4}

lemma force_tip (b : Stable core B) (n : total B < 0) : ({2} : Row) ∈ B ∨ ({3} : Row) ∈ B := by
  obtain ⟨_,j,_,t⟩ := total_counts b n
  by_contra! a
  have d : B ∩ low 0 1 ⊆ {∅} := by
    intro X x
    obtain ⟨u,v⟩ := mem_inter.mp x
    rw [left_free] at v
    simp only [mem_insert,mem_singleton] at v ⊢
    rcases v with rfl|rfl|rfl|rfl <;> tauto
  have e := card_le_card d
  rw [card_singleton] at e
  omega

lemma forced_wing (b : Stable core B) (n : total B < 0) (u : ({p} : Row) ∈ B)
    (l : ∀ X ∈ L, X ∈ required ∨ X ∈ low 2 3 ∨ ∃ Y ∈ low 2 3, X = Y ∪ {p})
    (r : ∀ X ∈ cube, X ∉ L → X ∪ {p} ∈ high 2 3 ∧ X ∪ {p} ≠ univ ∨
      X ∈ high 2 3 ∧ X ≠ univ) : B = L := by
  obtain ⟨h,_,d,_⟩ := total_counts b n
  have g := force_required b (on_spine b (.inr n))
  apply Subset.antisymm
  · intro X x
    by_contra v
    have y (Z) (z : Z ∈ B) (a : Z ∈ high 2 3) : Z = univ := by
      have w := mem_inter.mpr ⟨z,a⟩
      rwa [d,mem_singleton] at w
    rcases r X (in_cube X) v with z|z
    · exact z.2 (y _ (b.1 _ x _ u) z.1)
    exact z.2 (y _ x z.1)
  intro X x
  rcases l X x with v|v|⟨Y,v,rfl⟩
  · exact g v
  · exact h v
  exact b.1 _ (h v) _ u

theorem total_deficit (b : Stable core B) (n : total B < 0) : B = wingL ∨ B = wingR := by
  rcases force_tip b n with l|r
  · exact .inl (forced_wing b n l (by decide) (by decide))
  exact .inr (forced_wing b n r (by decide) (by decide))


end Frankl.TwoTriples
