module

public import Frankl.Geometry

/-!
# Isoperimetry with an arbitrary exit threshold

All terms are unnormalized integer counts. The first spacing in the
loss is 2^(dimension+1-order). Up to order dimension+1 this gives
the exact scaled loss in the boundary note. For higher orders, add
one copy of the cardinality per additional level.
-/

@[expose] public section
namespace Frankl
open Finset

/-- Sum of (2k-w)₊ at m successive doublings, starting at w. -/
def exitLoss : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m+1, w, k => (2*k-w) + exitLoss m (2*w) k

private def bend : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | m+1, w, a, b => min (2*a-w) (w-2*b) + bend m (2*w) a b

private theorem bends (m w a b : ℕ) (le : b ≤ a) :
    exitLoss m w a + exitLoss m w b = exitLoss m (2*w) (a+b) + bend m w a b := by
  induction m generalizing w with
  | zero => simp [exitLoss, bend]
  | succ m ih =>
    have x := ih (2*w)
    simp only [exitLoss, bend]
    omega

private theorem bend_cap (m w a b : ℕ) :
    bend m w a b ≤ 2*a-w ∧ bend m w a b ≤ 2*a-2*b := by
  induction m generalizing w with
  | zero => simp [bend]
  | succ m ih =>
    have x := ih (2*w)
    rw [bend]
    by_cases h : w ≤ 2*b <;> omega

/-- The first kink accounts for all crossings if a is smaller than
twice the first breakpoint. Otherwise the rest of the sum telescopes. -/
private theorem bend_bound (m r a b : ℕ) (le : b ≤ a) :
    2*(F a + F b + b) + bend (m+1) (2^r) a b ≤
    2*F (a+b) + (2*a-2^r-b) := by
  have join := F_join a b
  rw [min_eq_right le] at join
  have z := bend_cap m (2*2^r) a b
  rw [bend]
  by_cases big : a ≥ 2^r
  · by_cases hb : b ≤ 2^r <;> omega
  · cases r with
    | zero => norm_num at *; omega
    | succ r =>
      rw [pow_succ] at *
      by_cases ht : 2^r < a ∧ b < 2^r
      · have x := F_cross r (a-2^r) b (by omega) (by omega)
        rw [show 2^r+(a-2^r) = a by omega] at x
        omega
      · omega

theorem exitLoss_split (m r a b : ℕ) (le : b ≤ a) :
    2*(F a + F b + b) +
      (min (exitLoss (m+1) (2^r) a) (exitLoss m (2^(r+1)) a + b)
        + exitLoss (m+1) (2^r) b) ≤
    2*F (a+b) + exitLoss (m+1) (2^(r+1)) (a+b) := by
  have eq := bends (m+1) (2^r) a b le
  have h := bend_bound m r a b le
  have step : exitLoss (m+1) (2^r) a = (2*a-2^r) + exitLoss m (2*2^r) a := rfl
  rw [pow_succ, Nat.mul_comm (2^r) 2]
  omega

variable {α : Type*} [DecidableEq α] {s : Finset α} {A : CubeFamily α}

theorem shortfall_succ (m : ℕ) (s : Finset α) (A : CubeFamily α) :
    shortfall (m+1) s A ≤ shortfall m s A + #A := by
  unfold shortfall
  rw [show #A = ∑ _ ∈ A, 1 by simp, ← sum_add_distrib]
  apply sum_le_sum
  intros
  omega


private theorem one_more
    (h : ∀ t ≤ #s, #s * #A + shortfall t s A ≤
      boundary s A + 2*F #A + exitLoss t (2^(#s+1-t)) #A)
    (m : ℕ) (hm : m ≤ #s+1) :
    #s * #A + shortfall m s A ≤
      boundary s A + 2*F #A + exitLoss m (2^(#s+1-m)) #A := by
  by_cases he : m ≤ #s
  · exact h m he
  · rw [show m = #s+1 by omega, Nat.sub_self, pow_zero, exitLoss]
    have low := h #s le_rfl
    rw [show #s+1-#s = 1 by omega, pow_one] at low
    have rise := shortfall_succ #s s A
    rw [Nat.mul_one]
    omega

/-- Arbitrary m up to dimension plus one. The last summand on the right
is 2^d G_m(k / 2^d) in the manuscript. -/
theorem IsIdeal.exit_profile (h : IsIdeal s A) (m : ℕ) (hm : m ≤ #s+1) :
    #s * #A + shortfall m s A ≤
      boundary s A + 2*F #A + exitLoss m (2^(#s+1-m)) #A := by
  induction s using Finset.induction_on generalizing A m with
  | empty =>
    apply one_more _ m hm
    intro t ht
    simp only [card_empty, Nat.le_zero] at ht
    subst t
    simp [shortfall]
  | @insert i s hi ih =>
    apply one_more _ m hm
    intro t ht
    cases t with
    | zero => simpa [shortfall, exitLoss] using h.edge_bound
    | succ t =>
      have nested := card_le_card h.nested
      have split := h.boundary_split hi
      have short := h.shortfall_split hi t
      rw [card_insert_of_notMem hi] at ht
      have left := ih h.low (t+1) ht
      have less := ih h.low t (by omega)
      have right := ih h.high (t+1) ht
      have step := exitLoss_split t (#s-t) _ _ nested
      rw [show #s+1-t = #s-t+1 by omega] at less
      rw [card_insert_of_notMem hi, h.card_split hi, Nat.succ_mul, Nat.mul_add,
        show #s+1+1-(t+1) = #s-t+1 by omega]
      rw [show #s+1-(t+1) = #s-t by omega] at left right
      omega

/-- Higher orders need only a further linear term. -/
theorem IsIdeal.exit_profile_all (h : IsIdeal s A) (m : ℕ) :
    #s * #A + shortfall m s A ≤
      boundary s A + 2*F #A +
        exitLoss (min m #s) (2^(#s+1-min m #s)) #A + (m-#s)*#A := by
  by_cases small : m ≤ #s
  · rw [min_eq_left small, Nat.sub_eq_zero_of_le small, Nat.zero_mul, Nat.add_zero]
    exact h.exit_profile m (by omega)
  rw [min_eq_right (by omega : #s ≤ m)]
  have low := h.exit_profile #s (by omega)
  have upper : shortfall m s A ≤ shortfall #s s A + (m-#s)*#A := by
    have eq : (m-#s)*#A = ∑ _ ∈ A, (m-#s) := by simp [Nat.mul_comm]
    unfold shortfall
    rw [eq, ← sum_add_distrib]
    apply sum_le_sum
    intros
    omega
  omega

end Frankl
