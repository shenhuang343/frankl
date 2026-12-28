module

public import Frankl.CompleteRows

/-!
# Unrestricted and augmented 71/47 criteria for Frankl's conjecture
-/

@[expose] public section
namespace Frankl.CountAll
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Truncation WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

theorem exact_bound (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    #P^(47*#P)*2^(142*#P) < 2^(94*(∑ X ∈ P, #X)) := by
  apply (Truncation.exact_test (by omega)).mp
  rw [whole_weight]
  exact full cl r m

theorem full_gap (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    log #P/(2*log 2)+71/47 < (∑ X ∈ P, (#X:ℝ))/#P := by
  have p : 0 < #P := by omega
  have h := Truncation.strict_test p (exact_bound cl r m)
  rw [Nat.cast_sum] at h
  apply (lt_div_iff₀ (by exact_mod_cast p : 0 < (#P:ℝ))).mpr
  rw [show log #P/(2*log 2) = lg #P/2 by unfold lg; ring]
  linarith only [h]

/-- Both numerator and denominator are computed on the original family. -/
theorem abundant (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#P ≤ log #P/(2*log 2)+71/47) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (full_gap cl (fun _ => fails_stop cl r) (five cl r z)).not_ge low

theorem abundant_integer (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(94*(∑ X ∈ P, #X)) ≤ #P^(47*#P)*2^(142*#P)) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (exact_bound cl (fun _ => fails_stop cl r) (five cl r z)).not_ge low

lemma empty_strict (r : Strict P) : Strict (insert ∅ P) := by
  intro i
  rw [empty_degree]
  exact (r i).trans_le (card_le_card (subset_insert ..))

theorem augmented_gap (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Strict P) :
    #(insert ∅ P)^(47*#(insert ∅ P))*2^(142*#(insert ∅ P)) < 2^(94*(∑ X ∈ P, #X)) := by
  have s := empty_strict r
  have a := insert_empty cl
  have v := exact_bound a (fun _ => fails_stop a s)
    ((five cl r z).trans (card_le_card (subset_insert ..)))
  by_cases e : ∅ ∈ P
  · simpa only [insert_eq_of_mem e] using v
  simpa only [sum_insert e,card_empty,zero_add] using v

/-- One can always include the empty set in the mean. The conclusion
still concerns the original row count. -/
theorem augmented (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#(insert ∅ P) ≤ log #(insert ∅ P)/(2*log 2)+71/47) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  have p : 0 < #(insert ∅ P) := card_pos.mpr (insert_nonempty ..)
  have h := Truncation.strict_test p (augmented_gap cl z r)
  rw [Nat.cast_sum] at h
  have u := (div_le_iff₀ (by exact_mod_cast p : 0 < (#(insert ∅ P):ℝ))).mp low
  rw [show log #(insert ∅ P)/(2*log 2) = lg #(insert ∅ P)/2 by unfold lg;ring] at u
  linarith only [h,u]

theorem augmented_integer (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(94*(∑ X ∈ P, #X)) ≤ #(insert ∅ P)^(47*#(insert ∅ P))*2^(142*#(insert ∅ P))) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (augmented_gap cl z r).not_ge low

end Frankl.CountAll
