module

public import Frankl.ParityDivisor

/-!
# A bounded integral vector for clearing all marked balances
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {S T : Finset ι} {i j : ι}


theorem bounded_copies (k : ι) (s : StrictRows M) (a : ∀ i, ParityRow (M i))
    {y : ι → ℝ} (p : 0 ≤ y) (b : ParityRow y)
    (x : ∀ i, M i ⬝ᵥ M i ≤ ((2:ℝ)^(Fintype.card ι - 1))^2)
    (z : y ⬝ᵥ y ≤ ((2:ℝ)^(Fintype.card ι - 1))^2) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ 2^((Fintype.card ι - 1)^2)) ∧
      ∀ j, y j ≤ ∑ i, (c i:ℝ)*M i j := by
  let B : ℝ := 2^(Fintype.card ι - 1)
  have u : 0 < B := by unfold B;positivity
  have d : B ≤ |M.det| := by
    obtain ⟨n,e⟩ := det_multiple k a
    have t : 0 < n := by
      by_contra! g
      rw [Nat.eq_zero_of_le_zero g,Nat.cast_zero,mul_zero] at e
      exact (M.isUnit_iff_isUnit_det.mp (row_unit s)).ne_zero (abs_eq_zero.mp e)
    rw [e]
    exact le_mul_of_one_le_right u.le (by exact_mod_cast t)
  have h (i : ι) : ∃ m : ℕ, |Mᵀ.cramer y i| = B * m := by
    rw [cramer_transpose_apply]
    refine det_multiple k (fun j => ?_)
    by_cases e : j = i
    · subst j
      rw [updateRow_self]
      exact b
    rw [updateRow_ne e]
    exact a j
  choose c w using h
  refine ⟨c,fun i => ?_,fun j => ?_⟩
  · have r : B * c i ≤ B^Fintype.card ι := by
      rw [← w,cramer_transpose_apply]
      apply square_det_bound _ u.le
      intro j
      by_cases e : j = i
      · subst j
        rw [updateRow_self]
        exact z
      rw [updateRow_ne e]
      exact x j
    have l : B^Fintype.card ι = B * (2:ℝ)^((Fintype.card ι - 1)^2) := by
      rw [sq,pow_mul]
      change B^Fintype.card ι = B * B^(Fintype.card ι - 1)
      rw [mul_comm,← pow_succ,Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨k⟩)]
    rw [l] at r
    exact_mod_cast (le_of_mul_le_mul_left r u)
  have g := congrFun (abs_cramer s p) j
  change (∑ i, M i j * |Mᵀ.cramer y i|) = |M.det| * y j at g
  simp only [w] at g
  apply le_of_mul_le_mul_left _ u
  refine (mul_le_mul_of_nonneg_right d (p j)).trans (le_of_eq ?_)
  rw [← g,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Frankl.SmallExtension
