module

public import Frankl.LevelInduction

/-!
# An additive criterion of eight fifths with both counting conventions
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {m w : ℕ}

lemma no_integer_tie (p : 0 < m) : m^(5*m)*2^(16*m) ≠ 2^(10*w) := by
  intro e
  have d : m ∣ 2^(10*w) := by
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨k,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  have y : 2^(k*(5*m)+16*m) = 2^(10*w) := by
    rw [pow_add,pow_mul,← h]
    exact e
  have z := (Nat.pow_right_inj (by decide : 1 < 2)).mp y
  have l : k*(5*m) = 5*(k*m) := by ring
  have v : 5 ∣ m := by omega
  rw [h] at v
  exact (show ¬ (5:ℕ) ∣ 2 by decide) ((by decide : Nat.Prime 5).dvd_of_dvd_pow v)

lemma log_price (p : 0 < m) :
    log ((m:ℝ)^(5*m)*2^(16*m)) = 5*((m:ℝ)*lg m+16/5*m)*log 2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  unfold lg
  have u := ln
  field_simp

lemma exact_test (p : 0 < m) : (m:ℝ)*lg m+16/5*m ≤ 2*w ↔
    m^(5*m)*2^(16*m) < 2^(10*w) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [lt_iff_le_and_ne,and_iff_left (no_integer_tie p)]
  have c : m^(5*m)*2^(16*m) ≤ 2^(10*w) ↔
      (m:ℝ)^(5*m)*2^(16*m) ≤ 2^(10*w) := by norm_cast
  conv_rhs => rw [c,← log_le_log_iff (by positivity) (by positivity),log_price p,log_pow]
  push_cast
  rw [mul_le_mul_iff_left₀ ln]
  constructor <;> intro u <;> linarith only [u]

lemma strict_test (p : 0 < m) (s : m^(5*m)*2^(16*m) < 2^(10*w)) :
    (m:ℝ)*lg m+16/5*m < 2*w := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have u : (m:ℝ)^(5*m)*2^(16*m) < 2^(10*w) := by exact_mod_cast s
  have v := log_lt_log (by positivity) u
  rw [log_price p,log_pow] at v
  push_cast at v
  linarith only [lt_of_mul_lt_mul_right v ln.le]

theorem exact_bound (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    #P^(5*#P)*2^(16*#P) < 2^(10*(∑ X ∈ P, #X)) := by
  apply (LevelGap.exact_test (by omega)).mp
  rw [CountAll.whole_weight]
  exact full cl r m

theorem full_gap (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    log #P/(2*log 2)+8/5 < (∑ X ∈ P, (#X:ℝ))/#P := by
  have p : 0 < #P := by omega
  have h := LevelGap.strict_test p (exact_bound cl r m)
  rw [Nat.cast_sum] at h
  apply (lt_div_iff₀ (by exact_mod_cast p : 0 < (#P:ℝ))).mpr
  rw [show log #P/(2*log 2) = lg #P/2 by unfold lg; ring]
  linarith only [h]

/-- Both numerator and denominator are computed on the original family. -/
theorem abundant (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#P ≤ log #P/(2*log 2)+8/5) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (full_gap cl (fun _ => fails_stop cl r) (five cl r z)).not_ge low

theorem abundant_integer (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(10*(∑ X ∈ P, #X)) ≤ #P^(5*#P)*2^(16*#P)) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (exact_bound cl (fun _ => fails_stop cl r) (five cl r z)).not_ge low

lemma empty_strict (r : Strict P) : Strict (insert ∅ P) := by
  intro i
  rw [empty_degree]
  exact (r i).trans_le (card_le_card (subset_insert ..))

theorem augmented_gap (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Strict P) :
    #(insert ∅ P)^(5*#(insert ∅ P))*2^(16*#(insert ∅ P)) < 2^(10*(∑ X ∈ P, #X)) := by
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
    (low : (∑ X ∈ P, (#X:ℝ))/#(insert ∅ P) ≤ log #(insert ∅ P)/(2*log 2)+8/5) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  have p : 0 < #(insert ∅ P) := card_pos.mpr (insert_nonempty ..)
  have h := LevelGap.strict_test p (augmented_gap cl z r)
  rw [Nat.cast_sum] at h
  have u := (div_le_iff₀ (by exact_mod_cast p : 0 < (#(insert ∅ P):ℝ))).mp low
  rw [show log #(insert ∅ P)/(2*log 2) = lg #(insert ∅ P)/2 by unfold lg;ring] at u
  linarith only [h,u]

theorem augmented_integer (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(10*(∑ X ∈ P, #X)) ≤ #(insert ∅ P)^(5*#(insert ∅ P))*2^(16*#(insert ∅ P))) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (augmented_gap cl z r).not_ge low

end Frankl.LevelGap
