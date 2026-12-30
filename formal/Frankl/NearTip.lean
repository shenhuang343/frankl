module

public import Frankl.OverlapClean

/-!
# Comparing the two one-tip sections
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

def only (p q : Fin 4) := cube.filter fun T => p ∈ T ∧ q ∉ T

lemma only_iff : T ∈ only p q ↔ p ∈ T ∧ q ∉ T := by simp [only,in_cube]

lemma high_flip (p q : Fin 4) : high p q = high q p := by
  ext
  rw [high_iff,high_iff,and_comm]

lemma cut (B : Cells) (p q : Fin 4) : B.filter (p ∈ ·) = (B ∩ high p q) ∪ (B ∩ only p q) := by
  ext
  simp only [mem_filter,mem_union,mem_inter,high_iff,only_iff]
  tauto

lemma cut_count (B : Cells) (p q : Fin 4) :
    #(B.filter (p ∈ ·)) = #(B ∩ high p q) + #(B ∩ only p q) := by
  rw [cut B p q,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ x y =>
    (only_iff.mp (mem_inter.mp y).2).2 (high_iff.mp (mem_inter.mp x).2).2

def skew (B : Cells) : ℤ := (#(B ∩ only 2 3):ℤ) - #(B ∩ only 3 2)

lemma bias_diff (B : Cells) : bias B 2 - bias B 3 = 2*skew B := by
  unfold skew bias
  rw [cut_count B 2 3,cut_count B 3 2,high_flip 3 2]
  omega

lemma skew_small (r : required ⊆ B) : -3 ≤ skew B ∧ skew B ≤ 3 := by
  have v := card_le_card (show B ∩ only 2 3 ⊆ only 2 3 from inter_subset_right)
  have w := card_le_card (show B ∩ only 3 2 ⊆ only 3 2 from inter_subset_right)
  rw [show #(only 2 3) = 4 by decide] at v
  rw [show #(only 3 2) = 4 by decide] at w
  have a := card_pos.mpr (show (B ∩ only 2 3).Nonempty from
    ⟨left,mem_inter.mpr ⟨r (by decide),by decide⟩⟩)
  have b := card_pos.mpr (show (B ∩ only 3 2).Nonempty from
    ⟨right,mem_inter.mpr ⟨r (by decide),by decide⟩⟩)
  unfold skew
  omega

lemma with_rows (c : Stable core B) (v : B.Nonempty) : univ ∈ B := by
  obtain ⟨T,t⟩ := v
  have a := c.2 _ t univ (by decide)
  rw [union_eq_right.mpr (subset_univ _)] at a
  exact a

lemma on_axis (c : Stable core B) (v : B.Nonempty) (t : total B = 0) : (B ∩ low 2 3).Nonempty := by
  have a := card_pos.mpr (show (B ∩ high 2 3).Nonempty from
    ⟨univ,mem_inter.mpr ⟨with_rows c v,by decide⟩⟩)
  by_contra! h
  have x := without_spine c h
  unfold total gap at t
  rw [h,card_empty] at t
  omega


end Frankl.NearOverlap
