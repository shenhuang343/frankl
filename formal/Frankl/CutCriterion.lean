module

public import Frankl.CutInduction

/-!
# The inclusive mean size test at 71/47
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

theorem unrounded (cl : Joined P) (r : Reduces P) :
    (#(P.erase ∅):ℝ)*lg #(P.erase ∅)+142/47*#(P.erase ∅) ≤ 2*AverageGap.mass P := by
  rw [← erase_zero]
  exact total_gap (without_empty cl) (downward r (erase_subset ..)) (notMem_erase _ _)

variable {m w : ℕ}

lemma no_integer_tie (p : 0 < m) : m^(47*m)*2^(142*m) ≠ 2^(94*w) := by
  intro e
  have d : m ∣ 2^(94*w) := by
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨k,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  have y : 2^(k*(47*m)+142*m) = 2^(94*w) := by
    rw [pow_add,pow_mul,← h]
    exact e
  have z := (Nat.pow_right_inj (by decide : 1 < 2)).mp y
  have l : k*(47*m) = 47*(k*m) := by ring
  have v : 47 ∣ m := by omega
  rw [h] at v
  exact (show ¬ (47:ℕ) ∣ 2 by decide) ((by decide : Nat.Prime 47).dvd_of_dvd_pow v)

lemma log_price (p : 0 < m) :
    log ((m:ℝ)^(47*m)*2^(142*m)) = 47*((m:ℝ)*lg m+142/47*m)*log 2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  unfold lg
  have u := ln
  field_simp

lemma exact_test (p : 0 < m) : (m:ℝ)*lg m+142/47*m ≤ 2*w ↔
    m^(47*m)*2^(142*m) < 2^(94*w) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [lt_iff_le_and_ne,and_iff_left (no_integer_tie p)]
  have c : m^(47*m)*2^(142*m) ≤ 2^(94*w) ↔
      (m:ℝ)^(47*m)*2^(142*m) ≤ 2^(94*w) := by norm_cast
  conv_rhs => rw [c,← log_le_log_iff (by positivity) (by positivity),log_price p,log_pow]
  push_cast
  rw [mul_le_mul_iff_left₀ ln]
  constructor <;> intro u <;> linarith only [u]

lemma strict_test (p : 0 < m) (s : m^(47*m)*2^(142*m) < 2^(94*w)) :
    (m:ℝ)*lg m+142/47*m < 2*w := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have u : (m:ℝ)^(47*m)*2^(142*m) < 2^(94*w) := by exact_mod_cast s
  have v := log_lt_log (by positivity) u
  rw [log_price p,log_pow] at v
  push_cast at v
  linarith only [lt_of_mul_lt_mul_right v ln.le]

theorem integer_gap (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Reduces P) :
    #(P.erase ∅)^(47*#(P.erase ∅))*2^(142*#(P.erase ∅)) < 2^(94*(∑ X ∈ P, #X)) := by
  apply (exact_test (positive_rows z)).mp
  rw [Nat.cast_sum]
  exact unrounded cl r

theorem strict_average (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Reduces P) :
    log #(P.erase ∅)/(2*log 2)+71/47 < (∑ X ∈ P, (#X:ℝ))/#(P.erase ∅) := by
  have p := positive_rows z
  have h := strict_test p (integer_gap cl z r)
  rw [Nat.cast_sum] at h
  apply (lt_div_iff₀ (by exact_mod_cast p : 0 < (#(P.erase ∅):ℝ))).mpr
  rw [show log #(P.erase ∅)/(2*log 2) = lg #(P.erase ∅)/2 by unfold lg; ring]
  linarith only [h]

/-- The mean in the hypothesis counts only nonempty sets. The degree in the
conclusion and the half-frequency threshold refer to the original family. -/
theorem abundant (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#(P.erase ∅) ≤ log #(P.erase ∅)/(2*log 2)+71/47) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (strict_average cl z (fun _ => fails_stop cl r)).not_ge low

theorem abundant_integer (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(94*(∑ X ∈ P, #X)) ≤ #(P.erase ∅)^(47*#(P.erase ∅))*2^(142*#(P.erase ∅))) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (integer_gap cl z (fun _ => fails_stop cl r)).not_ge low

end Frankl.Truncation
