module

public import Frankl.QuarterBound

/-!
# An additive test at seven quarters under twenty-four local estimates
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem exact_bound (rule : Rule α) (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) :
    #P^(2*#P)*2^(7*#P) < 2^(4*(∑ X ∈ P, #X)) := by
  apply (integer (by omega)).mp
  rw [CountAll.whole_weight]
  exact strict_total rule cl r m

theorem full_gap (rule : Rule α) (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) :
    log #P/(2*log 2)+7/4 < (∑ X ∈ P, (#X:ℝ))/#P := by
  have p : 0 < #P := by omega
  have h := (integer p).mpr (QuarterMean.exact_bound rule cl r m)
  rw [Nat.cast_sum] at h
  apply (lt_div_iff₀ (by exact_mod_cast p : 0 < (#P:ℝ))).mpr
  rw [show log #P/(2*log 2) = lg #P/2 by unfold lg; ring]
  linarith only [h]

/-- Both numerator and denominator are computed on the original family. -/
theorem abundant (rule : Rule α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#P ≤ log #P/(2*log 2)+7/4) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (QuarterMean.full_gap rule cl r (five cl r z)).not_ge low

theorem abundant_integer (rule : Rule α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(4*(∑ X ∈ P, #X)) ≤ #P^(2*#P)*2^(7*#P)) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (QuarterMean.exact_bound rule cl r (five cl r z)).not_ge low

theorem augmented_gap (rule : Rule α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Strict P) :
    #(insert ∅ P)^(2*#(insert ∅ P))*2^(7*#(insert ∅ P)) < 2^(4*(∑ X ∈ P, #X)) := by
  have s := empty_strict r
  have a := insert_empty cl
  have v := QuarterMean.exact_bound rule a s
    ((five cl r z).trans (card_le_card (subset_insert ..)))
  by_cases e : ∅ ∈ P
  · simpa only [insert_eq_of_mem e] using v
  simpa only [sum_insert e,card_empty,zero_add] using v

/-- One can always include the empty set in the mean. The conclusion
still concerns the original row count. -/
theorem augmented (rule : Rule α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#(insert ∅ P) ≤ log #(insert ∅ P)/(2*log 2)+7/4) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  have p : 0 < #(insert ∅ P) := card_pos.mpr (insert_nonempty ..)
  have h := (integer p).mpr (QuarterMean.augmented_gap rule cl z r)
  rw [Nat.cast_sum] at h
  have u := (div_le_iff₀ (by exact_mod_cast p : 0 < (#(insert ∅ P):ℝ))).mp low
  rw [show log #(insert ∅ P)/(2*log 2) = lg #(insert ∅ P)/2 by unfold lg;ring] at u
  linarith only [h,u]

theorem augmented_integer (rule : Rule α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(4*(∑ X ∈ P, #X)) ≤ #(insert ∅ P)^(2*#(insert ∅ P))*2^(7*#(insert ∅ P))) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (QuarterMean.augmented_gap rule cl z r).not_ge low

theorem after_nine (rule : Rule α) (cl : Joined P) (r : Reduces P) (m : 10 ≤ #P) :
    log #P/(2*log 2)+7/4 < (∑ X ∈ P, (#X:ℝ))/#P := by
  have h := ten rule cl r m
  unfold AverageGap.mass at h
  apply (lt_div_iff₀ (by exact_mod_cast (by omega : 0 < #P) : 0 < (#P:ℝ))).mpr
  rw [show log #P/(2*log 2) = lg #P/2 by unfold lg; ring]
  linarith only [h]

end Frankl.QuarterMean
