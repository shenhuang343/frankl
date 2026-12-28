module

public import Frankl.StopScore

/-!
# Tail counts when the projection need not be weak

The hypotheses on row multiplicities are ordinary counting inequalities.
The section prices, the geometric stop and their derivation are external.
All section scores below are in eighths.
-/
@[expose] public section
namespace Frankl.StopTail

lemma at_five {p t q : ℕ} (pairs : p ≤ 2) (cost : t + 3*q ≤ 5+p) :
    2+p+t+q ≤ 11 := by omega

theorem at_six {p t q r : ℕ} (pairs : p ≤ 2) (cost : 2*q + 4*r ≤ 6+2*p)
    (unions : t*t ≤ 2*t + 12*q + 30*r) : 2+p+t+q+r ≤ 18 := by
  have b : 12*q + 30*r ≤ 72 := by omega
  by_contra! h
  have ht : 10 ≤ t := by omega
  nlinarith [Nat.mul_le_mul ht (show 8 ≤ t-2 by omega),Nat.mul_sub t t 2]

theorem at_seven {p t q r u : ℕ} (pairs : p ≤ 2)
    (cost : q + 3*r + 5*u ≤ 3+3*p+t)
    (unions : t*t ≤ t + 12*q + 30*r + 20*u)
    (no_single : u = 0 → (r ≤ 1 → 4*t ≤ 28+12*r) ∧ (2 ≤ r → t ≤ 7))
    (one_single : u = 1 →
      (r ≤ 1 → 3*t ≤ 24+12*r) ∧ (2 ≤ r → t ≤ 14 ∨ 3*t ≤ 24+6*r)) :
    2+p+t+q+r+u ≤ 33 := by
  by_contra! large
  have ht : 11+r+2*u ≤ t := by omega
  have ub : t*t + 6*r + 40*u ≤ 13*t + 108 := by omega
  have small : u ≤ 1 := by
    by_contra! h
    have b : 15 ≤ t := by omega
    nlinarith [Nat.mul_le_mul b (show 2 ≤ t-13 by omega),Nat.mul_sub t t 13]
  rcases (show u = 0 ∨ u = 1 by omega) with h|h
  · have := no_single h
    omega
  have a := one_single h
  have few : r ≤ 3 := by
    by_contra! h
    have b : 17 ≤ t := by omega
    nlinarith [Nat.mul_le_mul b (show 4 ≤ t-13 by omega),Nat.mul_sub t t 13]
  omega

def prefixCap : ℕ → ℤ
  | 0 => 5149
  | 1 => 5042
  | 2 => 5042
  | 3 => 4983
  | 4 => 4881
  | 5 => 4666
  | 6 => 4316
  | _ => 3740

def tailCap : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 7
  | 5 => 11
  | 6 => 18
  | _ => 33

theorem stop_gap (s : ℕ) (few : s ≤ 7) :
    prefixCap s + (107-8*(s : ℤ))*tailCap s < 5437 := by
  have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem impossible {s : ℕ} {v b n c : ℤ} (few : s ≤ 7)
    (lower : 2*5437 ≤ v) (front : b ≤ prefixCap s) (last : n ≤ tailCap s)
    (cost : 0 ≤ c) (split : v ≤ 2*(b+(107-8*(s : ℤ))*n-8*c)) : False := by
  have h := stop_gap s few
  have := mul_le_mul_of_nonneg_left last (by omega : (0:ℤ) ≤ 107-8*(s : ℤ))
  omega

end Frankl.StopTail
