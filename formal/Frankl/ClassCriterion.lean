module

public import Frankl.ClassInduction

/-!
# Low-average cases of Frankl's conjecture from the expansion on generator classes
-/

@[expose] public section
namespace Frankl.ClassAverage
open Finset LocalWeights AverageGap Real CommonBinary WeakBias
open ConeGap (Reduces insert_empty empty_degree)

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

theorem total (cl : Joined P) (m : 3 ≤ #P) (r : Reduces P) :
    target #P ≤ mass P := by
  have p : P ⊆ (P.biUnion id).powerset :=
    fun X x => mem_powerset.mpr fun _ u => mem_biUnion.mpr ⟨X,x,u⟩
  have t := internal cl r (P.biUnion id)
  rw [inter_eq_left.mpr p] at t
  exact t m

variable {m w : ℕ}

lemma price_log (s : 5 ≤ m) :
    log ((2:ℝ)^26 * m^m * 3^(4*m-15)) =
      (2*target m+4*m)*log 2 := by
  have p : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_sub (show 15 ≤ 4*m by omega)]
  push_cast
  unfold target gain correction lg
  have n := ln
  field_simp
  ring

lemma paid_log (m w : ℕ) :
    log ((2:ℝ)^(2*w+4*m)) = (2*w+4*(m:ℝ))*log 2 := by
  rw [log_pow]
  push_cast
  rfl

theorem no_tie (s : 5 ≤ m) (t : target m ≤ w) :
    2^26 * m^m * 3^(4*m-15) < 2^(2*w+4*m) := by
  have p : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h : (2:ℝ)^26 * m^m * 3^(4*m-15) ≤ 2^(2*w+4*m) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [price_log s,paid_log]
    exact mul_le_mul_of_nonneg_right (by linarith only [t]) ln.le
  refine lt_of_le_of_ne (by exact_mod_cast h) ?_
  intro eq
  have d : 3 ∣ 2^(2*w+4*m) := by
    rw [← eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact (show ¬ (3:ℕ) ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow d)

lemma strict_price (s : 5 ≤ m) (e : 2^26 * m^m * 3^(4*m-15) < 2^(2*w+4*m)) :
    target m < w := by
  have p : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h : (2:ℝ)^26 * m^m * 3^(4*m-15) < 2^(2*w+4*m) := by exact_mod_cast e
  have u := log_lt_log (by positivity) h
  rw [price_log s,paid_log] at u
  have y := lt_of_mul_lt_mul_right u ln.le
  linarith only [y]

/-- Integer-only comparison for every strict counterexample, including families without ∅. -/
theorem integer_gap (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Strict P) :
    2^26 * #P^#P * 3^(4*#P-15) < 2^(2*(∑ X ∈ P, #X)+4*#P) := by
  have s := five cl r z
  have g := total cl (by omega) (fun _ => fails_stop cl r)
  apply no_tie s
  rwa [Nat.cast_sum]

/-- A strict additive gap, including the correction of order 1/m. -/
theorem strict_average (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (r : ∀ i, 2 * degree P i < #P) :
    log #P/(2*log 2) + gain + correction/#P < (∑ X ∈ P, (#X:ℝ))/#P := by
  have s := five cl r z
  have p : 0 < (#P:ℝ) := by exact_mod_cast (by omega : 0 < #P)
  have v := strict_price s (integer_gap cl z r)
  rw [Nat.cast_sum] at v
  apply (lt_div_iff₀ p).mpr
  rw [add_mul,div_mul_cancel₀ _ p.ne']
  rw [show log #P/(2*log 2) = lg #P/2 by unfold lg; ring]
  unfold target at v
  linarith only [v]

/-- A sufficient condition for Frankl's conjecture. No minimum counterexample is required. -/
theorem abundant (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#P ≤ log #P/(2*log 2) +
      (2*(log 3/log 2) - 2) + (13-15*(log 3/log 2)/2)/#P) :
    ∃ i, #P ≤ 2 * degree P i := by
  by_contra! r
  exact (strict_average cl z r).not_ge low

theorem abundant_integer (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(2*(∑ X ∈ P, #X)+4*#P) ≤ 2^26 * #P^#P * 3^(4*#P-15)) :
    ∃ i, #P ≤ 2 * degree P i := by
  by_contra! r
  exact (integer_gap cl z r).not_ge low

theorem abundant_uniform (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#P ≤ log #P/(2*log 2) + 7/6) :
    ∃ i, #P ≤ 2 * degree P i := by
  by_contra! r
  have v : 0 ≤ correction/#P := div_nonneg (by linarith [ranges.2.2.1]) (by positivity)
  exact (strict_average cl z r).not_ge (by linarith only [low,ranges.1,v])

/-- If the empty set is missing one can still use the enlarged row count in the bound. -/
theorem enlarged (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Strict P) :
    2^26 * #(insert ∅ P)^#(insert ∅ P) * 3^(4*#(insert ∅ P)-15) <
      2^(2*(∑ X ∈ P, #X)+4*#(insert ∅ P)) := by
  have x : Strict (insert ∅ P) := by
    intro i
    rw [empty_degree]
    exact (r i).trans_le (card_le_card (subset_insert ..))
  obtain ⟨X,u,n⟩ := z
  have b := integer_gap (insert_empty cl) ⟨X,mem_insert_of_mem u,n⟩ x
  by_cases e : ∅ ∈ P
  · simpa only [insert_eq_of_mem e] using b
  simpa only [sum_insert e,card_empty,zero_add] using b

end Frankl.ClassAverage
