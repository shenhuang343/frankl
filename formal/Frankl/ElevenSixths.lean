module

public import Frankl.AdjacentBound

/-!
# The mean size test with additive constant eleven sixths
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {m w : ℕ}

lemma price_thirds (p : 0 < m) :
    log ((m:ℝ)^(3*m)*2^(11*m)) = 3*((m:ℝ)*lg m+11/3*m)*log 2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  unfold lg
  have u := ln
  field_simp

lemma thirds_integer (p : 0 < m) : (m:ℝ)*lg m+11/3*m < 2*w ↔
    m^(3*m)*2^(11*m) < 2^(6*w) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have c : m^(3*m)*2^(11*m) < 2^(6*w) ↔
      (m:ℝ)^(3*m)*2^(11*m) < 2^(6*w) := by norm_cast
  conv_rhs => rw [c,← log_lt_log_iff (by positivity) (by positivity),price_thirds p,log_pow]
  push_cast
  rw [mul_lt_mul_iff_left₀ ln]
  constructor <;> intro u <;> linarith only [u]

theorem exact_bound (rule : Inputs α) (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) :
    #P^(3*#P)*2^(11*#P) < 2^(6*(∑ X ∈ P, #X)) := by
  apply (thirds_integer (by omega)).mp
  rw [CountAll.whole_weight]
  exact root_gap rule cl r m

theorem full_gap (rule : Inputs α) (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) :
    log #P/(2*log 2)+11/6 < (∑ X ∈ P, (#X:ℝ))/#P := by
  have p : 0 < #P := by omega
  have h := (thirds_integer p).mpr (AdjacentGap.exact_bound rule cl r m)
  rw [Nat.cast_sum] at h
  apply (lt_div_iff₀ (by exact_mod_cast p : 0 < (#P:ℝ))).mpr
  rw [show log #P/(2*log 2) = lg #P/2 by unfold lg; ring]
  linarith only [h]

/-- Both numerator and denominator are computed on the original family. -/
theorem abundant (rule : Inputs α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#P ≤ log #P/(2*log 2)+11/6) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (AdjacentGap.full_gap rule cl r (five cl r z)).not_ge low

theorem abundant_integer (rule : Inputs α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(6*(∑ X ∈ P, #X)) ≤ #P^(3*#P)*2^(11*#P)) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (AdjacentGap.exact_bound rule cl r (five cl r z)).not_ge low

theorem augmented_gap (rule : Inputs α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Strict P) :
    #(insert ∅ P)^(3*#(insert ∅ P))*2^(11*#(insert ∅ P)) < 2^(6*(∑ X ∈ P, #X)) := by
  have s := empty_strict r
  have a := insert_empty cl
  have v := AdjacentGap.exact_bound rule a s
    ((five cl r z).trans (card_le_card (subset_insert ..)))
  by_cases e : ∅ ∈ P
  · simpa only [insert_eq_of_mem e] using v
  simpa only [sum_insert e,card_empty,zero_add] using v

/-- One can always include the empty set in the mean. The conclusion
still concerns the original row count. -/
theorem augmented (rule : Inputs α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#(insert ∅ P) ≤ log #(insert ∅ P)/(2*log 2)+11/6) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  have p : 0 < #(insert ∅ P) := card_pos.mpr (insert_nonempty ..)
  have h := (thirds_integer p).mpr (AdjacentGap.augmented_gap rule cl z r)
  rw [Nat.cast_sum] at h
  have u := (div_le_iff₀ (by exact_mod_cast p : 0 < (#(insert ∅ P):ℝ))).mp low
  rw [show log #(insert ∅ P)/(2*log 2) = lg #(insert ∅ P)/2 by unfold lg;ring] at u
  linarith only [h,u]

theorem augmented_integer (rule : Inputs α) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(6*(∑ X ∈ P, #X)) ≤ #(insert ∅ P)^(3*#(insert ∅ P))*2^(11*#(insert ∅ P))) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (AdjacentGap.augmented_gap rule cl z r).not_ge low


lemma round_lower {m w k : ℕ}
    (e : m^(3*m)*2^(11*m) < 2^(6*w)) (q : 2^(6*(k-1)) ≤ m^(3*m)*2^(11*m)) :
    k ≤ w := by
  by_contra! v
  exact (q.trans_lt e).not_ge (Nat.pow_le_pow_right (by decide) (by omega))

theorem at731 (rule : Inputs α) (cl : Joined P) (r : Strict P) (m : #P=731) :
    4818 ≤ ∑ X ∈ P, #X := by
  have h := AdjacentGap.exact_bound rule cl r (by omega)
  rw [m] at h
  exact AdjacentGap.round_lower h (by decide +kernel)

theorem at731_without_empty (rule : Inputs α) (cl : Joined P) (r : Strict P)
    (m : #P=731) (e : ∅ ∉ P) :
    4825 ≤ ∑ X ∈ P, #X := by
  have u : #(insert ∅ P) = 732 := by rw [card_insert_of_notMem e,m]
  have h := AdjacentGap.exact_bound rule (insert_empty cl) (empty_strict r) (by omega)
  rw [u,sum_insert e,card_empty,zero_add] at h
  exact AdjacentGap.round_lower h (by decide +kernel)

end Frankl.AdjacentGap
