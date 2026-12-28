module

public import Frankl.UniformEvents

/-!
# An exact margin formula for uniform lifts
-/

@[expose] public section
namespace Frankl.Restricted
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {w : α → ℕ}

lemma add_score (d : Disjoint A B) (V : Finset α) (q : α → ℝ) :
    score V q (A ∪ B) = score V q A + score V q B := by
  rw [score,score,score,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [mark,sum_union d,mul_add]

lemma lower_score (hi : i ∈ V) (q : α → ℝ) :
    score V q (V.erase i).powerset = -q i * 2^(#V-1) := by
  have a : mark i (V.erase i).powerset = -(2:ℝ)^(#V-1) := by
    have u : ((V.erase i).powerset.filter (i ∈ ·)) = ∅ := by
      refine eq_empty_of_forall_notMem fun X x => ?_
      exact (subset_erase.mp (mem_powerset.mp (mem_filter.mp x).1)).2 (mem_filter.mp x).2
    rw [mark_eq,u,card_powerset,card_erase_of_mem hi]
    simp
  rw [score,← add_sum_erase _ _ hi,a,
    show ∑ j ∈ V.erase i, q j * mark j (V.erase i).powerset = 0 from cube_score _ _]
  ring

lemma box_old_score (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset)
    (z : ∀ i ∈ W, q i = 0) : score (V ∪ W) q (box A B) = #B * score V q A := by
  have e : score W q B = 0 := sum_eq_zero fun i hi => by rw [z i hi,zero_mul]
  rw [box_score d a b,e,mul_zero,add_zero]

theorem margin (h : i ∈ V) (d : Disjoint V W) (p : P ⊆ V.powerset) (s : ℕ)
    (z : ∀ j ∈ W, w j = 0) :
    netScore (V ∪ W) (box P (powersetCard s W)) w i =
      (#(enough s W) : ℤ) * netScore V P w i -
      (#(short s W) : ℤ) * (w i * (2:ℤ)^(#V-1)) := by
  have a : (V.erase i).powerset ⊆ V.powerset := powerset_mono.mpr (erase_subset ..)
  have b : ∀ j ∈ W, (w j : ℝ) = 0 := fun j hj => by rw [z _ hj,Nat.cast_zero]
  apply Int.cast_injective (α:=ℝ)
  rw [real_score,event_split h d p s,add_score (split_disjoint h d P s),
    box_old_score d a short_fit b,box_old_score d (event_fit h P) enough_fit b,lower_score h]
  push_cast
  rw [real_score]
  ring

lemma zero_point (p : P ⊆ V.powerset) (hi : i ∈ V) (e : w i = 0) :
    0 ≤ netScore V P w i := by
  suffices l : 0 ≤ (netScore V P w i : ℝ) by exact_mod_cast l
  rw [standard hi]
  apply sum_nonneg
  intro j hj
  by_cases h : j = i
  · subst j
    simp [e]
  exact mul_nonneg (by positivity) ((canonical hi p).others hj h)

end Frankl.Restricted
