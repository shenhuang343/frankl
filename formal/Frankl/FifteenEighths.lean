module

public import Frankl.WeightedRoot

/-!
# An average size test with additive constant 15/8
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {m w : ℕ}

lemma fourth_price (p : 0 < m) :
    log ((m:ℝ)^(4*m)*2^(15*m)) = 4*((m:ℝ)*lg m+15/4*m)*log 2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  unfold lg
  have u := ln
  field_simp

lemma fourths_integer (p : 0 < m) : (m:ℝ)*lg m+15/4*m < 2*w ↔
    m^(4*m)*2^(15*m) < 2^(8*w) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have c : m^(4*m)*2^(15*m) < 2^(8*w) ↔
      (m:ℝ)^(4*m)*2^(15*m) < 2^(8*w) := by norm_cast
  conv_rhs => rw [c,← log_lt_log_iff (by positivity) (by positivity),fourth_price p,log_pow]
  push_cast
  rw [mul_lt_mul_iff_left₀ ln]
  constructor <;> intro u <;> linarith only [u]

theorem exact_bound (rule : SmallBlocks.Data α) (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) :
    #P^(4*#P)*2^(15*#P) < 2^(8*(∑ X ∈ P, #X)) := by
  apply (fourths_integer (by omega)).mp
  rw [CountAll.whole_weight]
  exact WeightedGap.root_gap rule cl r m

theorem full_gap (rule : SmallBlocks.Data α) (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) :
    log #P/(2*log 2)+15/8 < (∑ X ∈ P, (#X:ℝ))/#P := by
  have p : 0 < #P := by omega
  have h := (fourths_integer p).mpr (WeightedGap.exact_bound rule cl r m)
  rw [Nat.cast_sum] at h
  apply (lt_div_iff₀ (by exact_mod_cast p : 0 < (#P:ℝ))).mpr
  rw [show log #P/(2*log 2) = lg #P/2 by unfold lg; ring]
  linarith only [h]

/-- Both numerator and denominator are computed on the original family. -/
theorem abundant (rule : SmallBlocks.Data α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#P ≤ log #P/(2*log 2)+15/8) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (WeightedGap.full_gap rule cl r (five cl r z)).not_ge low

theorem abundant_integer (rule : SmallBlocks.Data α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(8*(∑ X ∈ P, #X)) ≤ #P^(4*#P)*2^(15*#P)) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (WeightedGap.exact_bound rule cl r (five cl r z)).not_ge low

theorem augmented_gap (rule : SmallBlocks.Data α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Strict P) :
    #(insert ∅ P)^(4*#(insert ∅ P))*2^(15*#(insert ∅ P)) < 2^(8*(∑ X ∈ P, #X)) := by
  have s := empty_strict r
  have a := insert_empty cl
  have v := WeightedGap.exact_bound rule a s
    ((five cl r z).trans (card_le_card (subset_insert ..)))
  by_cases e : ∅ ∈ P
  · simpa only [insert_eq_of_mem e] using v
  simpa only [sum_insert e,card_empty,zero_add] using v

/-- One can always include the empty set in the mean. The conclusion
still concerns the original row count. -/
theorem augmented (rule : SmallBlocks.Data α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#(insert ∅ P) ≤ log #(insert ∅ P)/(2*log 2)+15/8) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  have p : 0 < #(insert ∅ P) := card_pos.mpr (insert_nonempty ..)
  have h := (fourths_integer p).mpr (WeightedGap.augmented_gap rule cl z r)
  rw [Nat.cast_sum] at h
  have u := (div_le_iff₀ (by exact_mod_cast p : 0 < (#(insert ∅ P):ℝ))).mp low
  rw [show log #(insert ∅ P)/(2*log 2) = lg #(insert ∅ P)/2 by unfold lg;ring] at u
  linarith only [h,u]

theorem augmented_integer (rule : SmallBlocks.Data α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(8*(∑ X ∈ P, #X)) ≤ #(insert ∅ P)^(4*#(insert ∅ P))*2^(15*#(insert ∅ P))) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (WeightedGap.augmented_gap rule cl z r).not_ge low


lemma round_lower {m w k : ℕ}
    (e : m^(4*m)*2^(15*m) < 2^(8*w)) (q : 2^(8*(k-1)) ≤ m^(4*m)*2^(15*m)) :
    k ≤ w := by
  by_contra! v
  exact (q.trans_lt e).not_ge (Nat.pow_le_pow_right (by decide) (by omega))

theorem at731 (rule : SmallBlocks.Data α) (cl : Joined P) (r : Strict P) (m : #P=731) :
    4848 ≤ ∑ X ∈ P, #X := by
  have h := WeightedGap.exact_bound rule cl r (by omega)
  rw [m] at h
  exact WeightedGap.round_lower h (by decide +kernel)

theorem at731_without_empty (rule : SmallBlocks.Data α) (cl : Joined P) (r : Strict P)
    (m : #P=731) (e : ∅ ∉ P) :
    4856 ≤ ∑ X ∈ P, #X := by
  have u : #(insert ∅ P) = 732 := by rw [card_insert_of_notMem e,m]
  have h := WeightedGap.exact_bound rule (insert_empty cl) (empty_strict r) (by omega)
  rw [u,sum_insert e,card_empty,zero_add] at h
  exact WeightedGap.round_lower h (by decide +kernel)

end Frankl.WeightedGap
