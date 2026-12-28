module

public import Frankl.GeneratorSum

/-!
# A quadratic and a linear bound for the binary profile
-/

@[expose] public section
namespace Frankl.ClassAverage
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma low_half {j n : ℕ} (s : j ≤ 2^n)
    (ih : (2*Frankl.F j + 2*j)*2^n ≤ n*j*2^n + 2*j*j) :
    (2*Frankl.F j + 2*j)*2^(n+1) ≤ (n+1)*j*2^(n+1) + 2*j*j := by
  rw [pow_succ]
  nlinarith only [ih,Nat.mul_le_mul_left j s]

theorem variance (n j : ℕ) (s : j ≤ 2^n) :
    (2*Frankl.F j + 2*j)*2^n ≤ n*j*2^n + 2*j*j := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero] at s
    rcases (show j=0 ∨ j=1 by omega) with h|h <;> simp [h]
  | succ n ih =>
    by_cases z : j ≤ 2^n
    · exact low_half z (ih _ z)
    let u := 2^(n+1) - j
    have h : u ≤ 2^n := by unfold u;rw [pow_succ];omega
    have a := low_half h (ih _ h)
    have e := F_complement (n+1) j s
    have d := full_cube (n+1)
    have f : 2*Frankl.F u + 2*((n+1)*j) = (n+1)*2^(n+1) + 2*Frankl.F j := by
      unfold u
      omega
    have g : u+j=2^(n+1) := by unfold u;omega
    rw [← g] at a f ⊢
    nlinarith only [a,congrArg (· * (u+j)) f]

lemma top_rank (n j : ℕ) (s : j ≤ 2^n) :
    (2*Frankl.F j + j)*2^n ≤ n*j*2^n+j*j := by
  have u := variance n j s
  nlinarith only [u,Nat.mul_le_mul_left j s]

/-- Any exponent is allowed, even when it exceeds the dimension. -/
theorem binary_line (n j r : ℕ) (s : j ≤ 2^n) (p : 0 < j) :
    (2*Frankl.F j + (r+1)*j)*2^n ≤ n*j*2^n+j*j*2^r := by
  induction r with
  | zero => simpa only [zero_add,one_mul,pow_zero,mul_one] using top_rank n j s
  | succ r ih =>
    by_cases z : 2^n ≤ j*2^r
    · rw [pow_succ]
      nlinarith only [ih,Nat.mul_le_mul_left j z]
    have rn : r ≤ n := by
      by_contra! k
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) k.le
      have g := Nat.le_mul_of_pos_left (2^r) p
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le rn
    rw [pow_add,mul_comm (2^r)] at z
    have t : j ≤ 2^d := Nat.le_of_mul_le_mul_right (le_of_not_ge z) (by positivity)
    have v := Nat.mul_le_mul_right (2^r) (variance d j t)
    rw [pow_add,pow_succ]
    nlinarith only [v]


end Frankl.ClassAverage
