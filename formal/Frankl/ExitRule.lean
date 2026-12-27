module

public import Frankl.Reserve

/-!
# Induction for piecewise linear exit estimates

The numerical premise is a comparison of two one-dimensional profiles
on nested faces. We work with profiles scaled by the ambient cube size.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

structure ExitRule (M : ℕ) (p : ℕ → ℕ → ℕ → ℝ) : Prop where
  base : ∀ m ≤ M, ∀ k ≤ 1, p m 0 k + (k:ℝ)*m ≤ 0
  zero : ∀ d a b : ℕ, b ≤ a → a ≤ 2^d →
    p 0 (d+1) (a+b) ≤ (a:ℝ)-b + p 0 d a + p 0 d b
  step : ∀ m < M, ∀ d a b : ℕ, b ≤ a → a ≤ 2^d →
    p (m+1) (d+1) (a+b) ≤ (a:ℝ)-b + p (m+1) d b +
      max (p (m+1) d a) (p m d a-(b:ℝ))

variable {α : Type*} [DecidableEq α] {s : Finset α} {A : CubeFamily α}
variable {M : ℕ} {p : ℕ → ℕ → ℕ → ℝ}

omit [DecidableEq α] in
private theorem card_cap (h : IsIdeal s A) : #A ≤ 2^#s := by
  rw [← card_powerset]
  exact card_le_card fun x hx => mem_powerset.mpr (h _ hx).1

theorem IsIdeal.exit_rule (h : IsIdeal s A) (valid : ExitRule M p) (m : ℕ) (hm : m ≤ M) :
    p m #s #A + (shortfall m s A:ℝ) ≤ boundary s A := by
  induction s using Finset.induction_on generalizing A m with
  | empty =>
    have b := valid.base m hm #A (by simpa using card_cap h)
    simpa [shortfall,exits,boundary] using b
  | @insert i s hi ih =>
    have nested := card_le_card h.nested
    have cap := card_cap h.low
    have split := congrArg (fun n : ℕ => (n:ℝ)) (h.boundary_split hi)
    push_cast at split
    have low := ih h.low m hm
    have up := ih h.high m hm
    rw [card_insert_of_notMem hi,h.card_split hi]
    cases m with
    | zero =>
      have val := valid.zero _ _ _ nested cap
      simp only [shortfall,Nat.zero_sub,sum_const_zero,Nat.cast_zero,add_zero] at low up ⊢
      linarith
    | succ r =>
      have less := ih h.low r (by omega)
      have bound := h.shortfall_split hi r
      have x := valid.step r hm _ _ _ nested cap
      have a : (shortfall (r+1) (insert i s) A:ℝ) ≤
          (shortfall (r+1) s (face₀ s A):ℝ) + shortfall (r+1) s (face₁ i s A) := by
        exact_mod_cast (bound.trans (Nat.add_le_add_right (min_le_left _ _) _))
      have b : (shortfall (r+1) (insert i s) A:ℝ) ≤
          (shortfall r s (face₀ s A):ℝ) + #(face₁ i s A) + shortfall (r+1) s (face₁ i s A) := by
        exact_mod_cast (bound.trans (Nat.add_le_add_right (min_le_right _ _) _))
      rcases le_total (p (r+1) #s #(face₀ s A)) (p r #s #(face₀ s A)-#(face₁ i s A)) with u|u
      · rw [max_eq_right u] at x
        linarith
      · rw [max_eq_left u] at x
        linarith

end Frankl
