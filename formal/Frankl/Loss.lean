module

public import Frankl.Profile

/-!
# Shortfall under a split
The losses are integer counts. The two child cubes have size N each.
-/

@[expose] public section
namespace Frankl

def oneLoss (N a : ℕ) : ℕ := 2*a - N

def twoLoss (N a : ℕ) : ℕ := oneLoss N a + (2*a - N/2)

/-- The amount needed to handle a single kink in the loss function. -/
private theorem kink (r a b : ℕ) (h : b ≤ a) :
    2*(F a+F b+b) + min (2*a-2*2^r) b + (2*b-2*2^r) ≤
    2*F (a+b) + (2*(a+b)-4*2^r) := by
  have join := F_join a b
  rw [min_eq_right h] at join
  by_cases cross : 2^r < a ∧ a < 2*2^r ∧ b < 2^r
  · have c := F_cross r (a-2^r) b (by omega) (by omega)
    rw [show 2^r+(a-2^r) = a by omega] at c
    omega
  · omega

theorem oneLoss_split (d a b : ℕ) (h : b ≤ a) (ha : a ≤ 2^d) :
    2*(F a+F b+b) + (min (oneLoss (2^d) a) b + oneLoss (2^d) b) ≤
    2*F (a+b) + oneLoss (2^(d+1)) (a+b) := by
  unfold oneLoss
  cases d with
  | zero =>
    have join := F_join a b
    simp only [pow_zero] at *
    omega
  | succ d =>
    have k := kink d a b h
    rw [pow_succ _ (d+1), pow_succ _ d]
    omega

theorem twoLoss_split (d a b : ℕ) (h : b ≤ a) (ha : a ≤ 2^d) :
    2*(F a+F b+b) +
      (min (twoLoss (2^d) a) (oneLoss (2^d) a + b) + twoLoss (2^d) b) ≤
    2*F (a+b) + twoLoss (2^(d+1)) (a+b) := by
  unfold twoLoss oneLoss
  have join := F_join a b
  rw [min_eq_right h] at join
  match d with
  | 0 => norm_num at *; omega
  | 1 => norm_num at *; omega
  | d+2 =>
    have k := kink d a b h
    rw [pow_succ _ (d+2), pow_succ _ (d+1), pow_succ _ d] at *
    by_cases ha' : a ≤ 2*2^d
    · omega
    · by_cases hb' : b ≤ 2*2^d
      · omega
      · omega

end Frankl
