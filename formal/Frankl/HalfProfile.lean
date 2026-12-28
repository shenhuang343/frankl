module

public import Frankl.CubeStability
public import Frankl.StopProfile

/-!
# Binary edge profile bounds at one sixth and one quarter
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def phi (r k : ℕ) : ℤ := (↑(r*k) : ℤ) - 2 * Frankl.F k

variable {r k t u v : ℕ}

lemma reflection (p : k ≤ 2^r) : phi r (2^r-k) = phi r k := by
  have e := F_complement r k p
  have a : r*(2^r-k)+r*k=r*2^r := by rw [← Nat.mul_add,Nat.sub_add_cancel p]
  have b := full_cube r
  unfold phi
  omega

lemma climb (r k : ℕ) : phi (r+1) k = phi r k + k := by
  unfold phi
  rw [Nat.succ_mul r]
  omega

lemma minimum (s : 3*k ≤ 2*2^r) : (k:ℤ) ≤ phi r k := by
  have := (simultaneous r k).2 s
  unfold phi
  omega

lemma third (s : 3*k ≤ 2^r) : 2*(k:ℤ) ≤ phi r k := by
  have := (simultaneous r k).1 s
  unfold phi
  omega

lemma sixth (s : 6*k ≤ 2^r) : 3*(k:ℤ) ≤ phi r k := by
  cases r with
  | zero =>
    rw [pow_zero] at s
    rw [show k=0 by omega]
    simp [phi]
  | succ r =>
    rw [pow_succ] at s
    rw [climb]
    have := third (show 3*k ≤ 2^r by omega)
    omega

lemma plateau (lo : 2^r ≤ 6*k) (hi : 3*k ≤ 2*2^r) :
    (2:ℤ)^r ≤ 2*phi r k := by
  have h : (2:ℤ)^r = (↑(2^r:ℕ) : ℤ) := by norm_cast
  rw [h]
  by_cases large : 2^r ≤ 2*k
  · have := minimum hi
    omega
  by_cases m : 2^r ≤ 3*k
  · have v := minimum (show 3*(2^r-k) ≤ 2*2^r by omega)
    rw [reflection (by omega)] at v
    omega
  by_cases l : 2^r ≤ 4*k
  · have := third (show 3*k ≤ 2^r by omega)
    omega
  cases r with
  | zero => simp at lo l; omega
  | succ r =>
    rw [pow_succ] at lo l ⊢
    have v := minimum (show 3*(2^r-k) ≤ 2*2^r by omega)
    rw [reflection (by omega)] at v
    rw [climb]
    omega

lemma corner (small : 4*k ≤ 2^r) :
    4*(k:ℤ) ≤ phi r k ∨ (2:ℤ)^r + 4*k ≤ 4*phi r k := by
  rcases r with _|_|r
  · simp at small
    rw [show k=0 by omega]
    simp [phi]
  · norm_num at small
    rw [show k=0 by omega]
    simp [phi]
  rw [pow_succ,pow_succ] at small
  rw [climb,climb,pow_succ,pow_succ]
  have hh : (2:ℤ)^r = (↑(2^r:ℕ) : ℤ) := by norm_cast
  rw [hh]
  by_cases s : 3*k ≤ 2^r
  · have := third s
    omega
  have e := minimum (show 3*(2^r-k) ≤ 2*2^r by omega)
  rw [reflection (by omega)] at e
  omega

lemma beyond (lo : 2^r ≤ u) (hi : 6*u ≤ 7*2^r) : 0 ≤ phi r u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have v := sixth (show 6*k ≤ 2^r by omega)
  have h := full_cube r
  unfold phi at *
  rw [Nat.mul_add,F_pow_add r k (by omega)]
  omega


lemma upper_floor (lo : 2^r ≤ 2*u) (hi : 6*u ≤ 7*2^r) :
    4*((2:ℤ)^r-u) ≤ phi r u ∨
    (2:ℤ)^r + 4*((2:ℤ)^r-u) ≤ 4*phi r u ∨ (2:ℤ)^r ≤ 2*phi r u := by
  have h : (2:ℤ)^r = (↑(2^r:ℕ) : ℤ) := by norm_cast
  by_cases w : 2^r ≤ u
  · have := beyond w hi
    omega
  by_cases s : 4*(2^r-u) ≤ 2^r
  · have b := corner s
    rw [reflection (by omega)] at b
    omega
  have b := plateau (show 2^r ≤ 6*(2^r-u) by omega) (by omega)
  rw [reflection (by omega)] at b
  omega

lemma charge_profile (small : 6*t ≤ 2^r) (big : 2^r ≤ 2*u)
    (parts : u+v = 2^r+t) (one : k ≤ u) (two : 2*k ≤ 2*v + 2^r + 2*t) :
    (2:ℤ)*v+2*k ≤ (2:ℤ)^r + phi r t + phi r u + phi r v := by
  have y := sixth small
  have h : (2:ℤ)^r = (↑(2^r:ℕ) : ℤ) := by norm_cast
  have b := upper_floor big (by omega)
  by_cases l : 6*v ≤ 2^r
  · have a := sixth l
    by_cases c : 2^r ≤ u
    · have := beyond c (by omega)
      omega
    omega
  have a := plateau (show 2^r ≤ 6*v by omega) (by omega)
  omega

lemma exact_half (small : 6*t ≤ 2^r) (big : 2^r ≤ 2*u)
    (parts : u+v = 2^r+t) (one : k ≤ u) (two : 2*k ≤ 2*v + 2^r + 2*t) :
    2*Frankl.F (2^r-t) + 2*Frankl.F v + 2*v + 2*Frankl.F u + 2*k + 2^r ≤
      (r+1)*(2*2^r) := by
  have y := charge_profile small big parts one two
  rw [← reflection (show t ≤ 2^r by omega),show (2:ℤ)^r = (↑(2^r:ℕ) : ℤ) by norm_cast] at y
  unfold phi at y
  have d : r*(2^r-t) + r*u + r*v = r*(2*2^r) := by
    rw [← Nat.mul_add,← Nat.mul_add]
    congr 1
    omega
  rw [Nat.succ_mul r]
  omega

lemma all_small (small : 6*t ≤ 2^r) :
    2*Frankl.F (2^r-t)+(r+1)*(2^r+t)+2^r ≤ (r+1)*(2*2^r) := by
  have y := sixth small
  rw [← reflection (show t ≤ 2^r by omega)] at y
  unfold phi at y
  have d : r*(2^r-t) + r*(2^r+t) = r*(2*2^r) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [Nat.succ_mul r,Nat.succ_mul r]
  omega

end Frankl.EdgeStability
