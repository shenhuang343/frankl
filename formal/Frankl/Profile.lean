module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Binary edge numbers
The extrema are defined by splitting an initial segment along its least
significant coordinate. All numbers are unnormalised integers.
-/

@[expose] public section
namespace Frankl

/-- Total number of binary ones below n, via the even and odd sublists. -/
def F (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else F (n / 2) + F ((n + 1) / 2) + n / 2
termination_by n
decreasing_by all_goals omega

@[simp] theorem F_zero : F 0 = 0 := by rw [F]; decide
@[simp] theorem F_one : F 1 = 0 := by rw [F]; decide

theorem F_even (a : ℕ) : F (2*a) = 2*F a + a := by
  by_cases h : a = 0
  · simp [h]
  rw [F, ite_eq_right (by omega), show 2*a/2 = a by omega,
    show (2*a+1)/2 = a by omega]
  omega

theorem F_odd (a : ℕ) : F (2*a+1) = F a + F (a+1) + a := by
  by_cases h : a = 0
  · simp [h]
  rw [F, ite_eq_right (by omega), show (2*a+1)/2 = a by omega,
    show (2*a+1+1)/2 = a+1 by omega]

private theorem parity (a : ℕ) : ∃ i, a = 2*i ∨ a = 2*i+1 :=
  ⟨a/2, by omega⟩

/-- The two-face edge comparison, proved by induction on the total size. -/
theorem F_join (a b : ℕ) : F a + F b + min a b ≤ F (a+b) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨x, hx | hx⟩ := parity a <;>
    obtain ⟨y, hy | hy⟩ := parity b <;> subst a <;> subst b
  · have h := F_join x y
    rw [show 2*x+2*y = 2*(x+y) by omega, F_even, F_even, F_even]
    omega
  · have h := F_join x y
    have k := F_join x (y+1)
    rw [show 2*x+(2*y+1) = 2*(x+y)+1 by omega, F_even, F_odd, F_odd,
      show x+y+1 = x+(y+1) by omega]
    omega
  · have h := F_join x y
    have k := F_join (x+1) y
    rw [show 2*x+1+2*y = 2*(x+y)+1 by omega, F_even, F_odd, F_odd,
      show x+y+1 = x+1+y by omega]
    omega
  · have h := F_join x (y+1)
    have k := F_join (x+1) y
    rw [show 2*x+1+(2*y+1) = 2*(x+y+1) by omega, F_odd, F_odd, F_even]
    rw [show x+(y+1) = x+y+1 by omega] at h
    rw [show x+1+y = x+y+1 by omega] at k
    omega
termination_by a+b
decreasing_by all_goals omega

/-- Adding the leading bit to t entries. -/
theorem F_pow_add (r t : ℕ) (ht : t ≤ 2^r) :
    F (2^r+t) = F (2^r) + F t + t := by
  induction r generalizing t with
  | zero =>
    simp only [pow_zero] at *
    by_cases h : t = 0
    · simp [h]
    rw [show t = 1 by omega, show (1:ℕ)+1 = 2*1 by decide, F_even]
    simp
  | succ r ih =>
    rw [pow_succ, Nat.mul_comm] at ht ⊢
    obtain ⟨x, hx | hx⟩ := parity t <;> subst t
    · rw [show 2*2^r+2*x = 2*(2^r+x) by omega, F_even, F_even, F_even,
        ih x (by omega)]
      omega
    · rw [show 2*2^r+(2*x+1) = 2*(2^r+x)+1 by omega, F_odd, F_even, F_odd,
        show 2^r+x+1 = 2^r+(x+1) by omega, ih x (by omega), ih (x+1) (by omega)]
      omega


/-- Reversing a full binary segment and complementing every bit. -/
theorem F_complement (r t : ℕ) (ht : t ≤ 2^r) :
    F (2^r-t) + r*t = F (2^r) + F t := by
  induction r generalizing t with
  | zero =>
    simp only [pow_zero] at *
    rcases (show t = 0 ∨ t = 1 by omega) with h|h <;> simp [h]
  | succ r ih =>
    rw [pow_succ, Nat.mul_comm] at ht ⊢
    rw [Nat.succ_mul r t, F_even]
    by_cases small : t ≤ 2^r
    · have p := ih t small
      rw [show 2*2^r-t = 2^r+(2^r-t) by omega, F_pow_add r _ (by omega)]
      omega
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2^r ≤ t by omega)
      subst t
      have p := ih x (by omega)
      have q := ih (2^r) le_rfl
      rw [Nat.sub_self, F_zero] at q
      rw [show 2*2^r-(2^r+x) = 2^r-x by omega, Nat.mul_add,
        F_pow_add r x (by omega)]
      omega

/-- The extra edges available across a power-of-two breakpoint. -/
theorem F_cross (r s b : ℕ) (hs : s ≤ 2^r) (hb : b ≤ 2^r) :
    F (2^r+s) + F b + b + min (min s b) (min (2^r-s) (2^r-b)) ≤ F (2^r+s+b) := by
  rw [F_pow_add r s hs]
  by_cases small : s+b ≤ 2^r
  · rw [Nat.add_assoc (2^r) s b, F_pow_add r (s+b) small]
    have h := F_join s b
    omega
  · let u := 2^r-s
    let v := 2^r-b
    have hx := F_complement r u (by dsimp [u]; omega)
    have hy := F_complement r v (by dsimp [v]; omega)
    have hz := F_complement r (u+v) (by dsimp [u,v]; omega)
    rw [show 2^r-u = s by dsimp [u]; omega] at hx
    rw [show 2^r-v = b by dsimp [v]; omega] at hy
    rw [Nat.mul_add] at hz
    have step := F_pow_add (r+1) (2^r-(u+v))
      (by rw [pow_succ]; omega)
    rw [pow_succ, Nat.mul_comm (2^r), F_even] at step
    rw [show 2*2^r+(2^r-(u+v)) = 2^r+s+b by dsimp [u,v]; omega] at step
    have h := F_join u v
    change _ + min (min s b) (min u v) ≤ _
    unfold u v at *
    omega

end Frankl
