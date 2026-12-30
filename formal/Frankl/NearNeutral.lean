module

public import Frankl.NearPush

/-!
# The two tip counts agree on a neutral section with nonpositive central bias
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

lemma neutral_cut (c : Stable core B) (v : B.Nonempty) (t : total B = 0)
    (n : centre B ≤ 0) (d : p=2 ∧ q=3 ∨ p=3 ∧ q=2) :
    #(B ∩ only p q) = #(insert spine (B ∩ low 2 3)) := by
  have g := force_required c (on_axis c v t)
  obtain ⟨x,y⟩ := axis_push c v t n
  have a : ∀ T ∈ only p q, T ∪ ends ∈ high 2 3 ∧
      ∀ R ∈ low 2 3, T ∪ ends = R ∪ ends → R ∪ {p} = T := by
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have b : ∀ T ∈ low 2 3, T ∪ {p} ∈ only p q ∧ (T ∪ {p}) ∩ spine = T := by
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have m : spine ∪ {p} ∈ required ∧ ({p} : Row) ∈ low 0 1 := by
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have w : insert spine (B ∩ low 2 3) ⊆ low 2 3 := insert_subset (by decide) inter_subset_right
  have z : B ∩ only p q = (insert spine (B ∩ low 2 3)).image (fun T => T ∪ {p}) := by
    ext T
    constructor
    · intro u
      obtain ⟨i,j⟩ := mem_inter.mp u
      have f := y (mem_inter.mpr ⟨c.1 _ i _ (axis_ends c v t n),(a _ j).1⟩)
      rcases mem_insert.mp f with l|l
      · exact mem_image.mpr ⟨spine,mem_insert_self ..,(a _ j).2 spine (by decide)
          (l.trans (by decide : (univ : Row) = spine ∪ ends))⟩
      obtain ⟨R,r,l⟩ := mem_image.mp l
      exact mem_image.mpr ⟨R,mem_insert_of_mem r,(a _ j).2 R (mem_inter.mp r).2 l.symm⟩
    intro u
    obtain ⟨R,r,rfl⟩ := mem_image.mp u
    refine mem_inter.mpr ⟨?_,(b _ (w r)).1⟩
    rcases mem_insert.mp r with rfl|r
    · exact g m.1
    exact c.1 _ (mem_inter.mp r).1 _ (x m.2)
  rw [z]
  apply card_image_of_injOn
  intro X i Y j h
  change X ∪ {p} = Y ∪ {p} at h
  exact (b X (w i)).2.symm.trans ((congrArg (· ∩ spine) h).trans (b Y (w j)).2)

lemma neutral_skew (c : Stable core B) (t : total B = 0) (n : centre B ≤ 0) : skew B = 0 := by
  rcases B.eq_empty_or_nonempty with h|h
  · rw [h]
    decide
  rw [skew,neutral_cut c h t n (p:=2) (q:=3) (by decide),
    neutral_cut c h t n (p:=3) (q:=2) (by decide),sub_self]


end Frankl.NearOverlap
