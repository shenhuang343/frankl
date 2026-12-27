module

public import Frankl.Arrows
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Paying the omission count with a truncated edge drop
Quantities in the two comparison lemmas are in units of the destination
weight. Both the zero truncation and every positive truncation are covered.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

/-- Here r is the threshold times the destination class size. -/
def tau (r : ℝ) : ℝ := min 1 (max (2-r) 0)

/-- Here u is the ratio of source class size to destination class size. -/
def drop (u r : ℝ) : ℝ := max (1-r*u) 0 - u*max (1-r) 0

theorem drop_nonneg {u : ℝ} (_hu : 0 ≤ u) (hu' : u ≤ 1) (r : ℝ) :
    0 ≤ drop u r := by
  unfold drop
  rcases le_total r 1 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith [le_max_left (1-r*u) (0:ℝ)]
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, sub_zero]
    exact le_max_right _ _

theorem drop_floor (u r : ℝ) : 1 - max 1 r * u ≤ drop u r := by
  have p := le_max_left (1-r*u) (0:ℝ)
  unfold drop
  rcases le_total r 1 with h|h
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    linarith
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    linarith

theorem single_drop {u w : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (pay : w ≤ 1-u) (small : w = 0 ∨ 2*u ≤ 1) (r : ℝ) :
    w*tau r ≤ drop u r := by
  have dn := drop_nonneg hu hu' r
  rcases small with h|h
  · simpa [h] using dn
  by_cases large : 2 ≤ r
  · unfold tau
    rw [max_eq_right (sub_nonpos.mpr large), min_eq_right zero_le_one, mul_zero]
    exact dn
  apply le_trans _ (drop_floor u r)
  unfold tau
  rcases le_total r 1 with low|high
  · rw [max_eq_left low, min_eq_left (le_trans (by linarith : 1 ≤ 2-r) (le_max_left _ _))]
    simpa using pay
  · rw [max_eq_right high]
    rw [max_eq_left (by linarith : 0 ≤ 2-r), min_eq_right (by linarith : 2-r ≤ 1)]
    nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 1-2*u by linarith),
      mul_le_mul_of_nonneg_right pay (show 0 ≤ 2-r by linarith)]


/-- Charge all incoming arrows at once. Existence of the zero-cost
predecessor and the upper bound on total size are enough. -/
theorem grouped_drop {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (u w : ι → ℝ) (h0 : ∀ x ∈ T, 0 ≤ u x)
    (hu : ∑ x ∈ T, u x ≤ 1) (cap : ∀ x ∈ T, w x ≤ 1)
    {o : ι} (ho : o ∈ T) (zero : w o = 0) (r : ℝ) :
    ∑ x ∈ T, w x * tau r ≤ ∑ x ∈ T, drop (u x) r := by
  have pos : 0 ≤ ∑ x ∈ T, drop (u x) r :=
    sum_nonneg fun x hx => drop_nonneg (h0 _ hx) ((single_le_sum h0 hx).trans hu) _
  have floor : (#T:ℝ) - max 1 r ≤ ∑ x ∈ T, drop (u x) r := by
    have t := sum_le_sum (s:=T) fun x _ => drop_floor (u x) r
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at t
    have hn : (0:ℝ) ≤ max 1 r := zero_le_one.trans (le_max_left _ _)
    have ub := mul_le_mul_of_nonneg_left hu hn
    apply le_trans _ t
    linarith
  have total : ∑ x ∈ T, w x ≤ (#T:ℝ)-1 := by
    have p := sum_le_sum (s:=T.erase o) fun x hx => cap x (mem_of_mem_erase hx)
    rw [← sum_erase_add _ _ ho, zero, add_zero]
    rw [sum_const, nsmul_eq_mul, mul_one,card_erase_of_mem ho,
      Nat.cast_sub (card_pos.mpr ⟨o,ho⟩), Nat.cast_one] at p
    exact p
  rw [← sum_mul]
  have ht : 0 ≤ tau r := le_min zero_le_one (le_max_right _ _)
  apply le_trans (mul_le_mul_of_nonneg_right total ht)
  by_cases k : (#T:ℝ) ≤ 1
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) ht) pos
  have two : (2:ℝ) ≤ #T := by
    have n : 1 < #T := by exact_mod_cast (lt_of_not_ge k)
    exact_mod_cast (show 2 ≤ #T by omega)
  by_cases big : 2 ≤ r
  · simp only [tau,max_eq_right (sub_nonpos.mpr big),min_eq_right zero_le_one,mul_zero]
    exact pos
  apply le_trans _ floor
  unfold tau
  rcases le_total r 1 with low|high
  · rw [max_eq_left low, min_eq_left (le_trans (by linarith : 1 ≤ 2-r) (le_max_left _ _))]
    simp
  · rw [max_eq_right high, max_eq_left (by linarith : 0 ≤ 2-r),
      min_eq_right (by linarith : 2-r ≤ 1)]
    nlinarith


theorem twice_le_power (n : ℕ) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    by_cases h : n = 0
    · simp [h]
    omega

variable {α : Type*} [DecidableEq α] {A : CubeFamily α}
variable {Z : Finset α} {i : α}

def sizeRatio (A : CubeFamily α) (Z X : Finset α) : ℝ := #(gens A X) / (#(gens A Z) : ℝ)

/-- A full group of arrows pays for all the bits lost from the closure on
deletion of i. The argument does not assume that individual arrows pay. -/
theorem arrows_pay (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z) (r : ℝ) :
    ∑ X ∈ arrows A Z i, (2*(#(extra i X Z) : ℝ)*sizeRatio A Z X)*tau r ≤
    ∑ X ∈ arrows A Z i, drop (sizeRatio A Z X) r := by
  have pos : (0:ℝ) < #(gens A Z) := by exact_mod_cast gen_pos A Z
  have nonneg (X) (_ : X ∈ arrows A Z i) : 0 ≤ sizeRatio A Z X := by
    unfold sizeRatio
    positivity
  have total : ∑ X ∈ arrows A Z i, sizeRatio A Z X ≤ 1 := by
    simp only [sizeRatio, ← sum_div]
    rw [div_le_iff₀ pos, one_mul]
    exact_mod_cast arrows_total hz i
  by_cases row : Z.erase i ∈ A
  · obtain ⟨ho,c⟩ := arrow_empty hi row
    refine grouped_drop _ _ _ nonneg total ?_ ho (by rw [c]; simp) _
    intro X hx
    have ca := (arrow_count hz hx).trans (card_filter_le _ _)
    have z := (Nat.mul_le_mul_left #(gens A X) (twice_le_power #(extra i X Z))).trans ca
    rw [Nat.mul_comm] at z
    rw [sizeRatio, ← mul_div_assoc, div_le_iff₀ pos, one_mul]
    exact_mod_cast z
  · apply sum_le_sum
    intro X hx
    have hcount := arrow_count_extra h hz hx row
    have ub := (single_le_sum nonneg hx).trans total
    have z : (2*(#(extra i X Z) : ℝ)+1)*sizeRatio A Z X ≤ 1 := by
      have c := Nat.add_le_add_right (twice_le_power #(extra i X Z)) 1
      have p := (Nat.mul_le_mul_left #(gens A X) c).trans hcount
      rw [Nat.mul_comm] at p
      rw [sizeRatio, ← mul_div_assoc, div_le_iff₀ pos, one_mul]
      exact_mod_cast p
    apply single_drop (nonneg _ hx) ub (by linarith) _ r
    by_cases e : #(extra i X Z) = 0
    · left; simp [e]
    right
    have big : (1:ℝ) ≤ #(extra i X Z) := by exact_mod_cast (show 1 ≤ #(extra i X Z) by omega)
    nlinarith [nonneg X hx]

end Frankl
