module

public import Frankl.Geometry

/-!
# A rational lower envelope for the binary edge boundary

All statements in this file use integer counts. If x vertices are used and y
are unused, e is the least possible edge boundary, before normalization.
-/

@[expose] public section
namespace Frankl

/-- Six pieces closed under the binary tent recursion, together with shorter
segments needed just above density 1/4. All endpoints are inclusive. -/
def EdgeLines (x y e : ℕ) : Prop :=
  (3*x ≤ x+y → 2*x ≤ e) ∧
  (3*x ≤ 2*(x+y) → x ≤ e) ∧
  (5*x ≤ x+y → 8*x ≤ 3*e) ∧
  (5*x ≤ 2*(x+y) → 5*x ≤ 3*e) ∧
  (5*x ≤ 4*(x+y) → 2*x ≤ 3*e) ∧
  (2*(x+y) ≤ 5*x → 2*x ≤ x+y → 4*(x+y) ≤ 3*e + 5*x) ∧
  (6*x ≤ x+y → 3*x ≤ e) ∧
  (12*x ≤ x+y → 4*x ≤ e) ∧
  (23*(x+y) ≤ 50*x → 2*x ≤ x+y → 2*(x+y) ≤ e + 3*x) ∧
  (4*x ≥ x+y → 10*x ≤ 3*(x+y) → 16*x ≤ 6*e + (x+y)) ∧
  (4*x ≥ x+y → 100*x ≤ 27*(x+y) → 8*x ≤ 2*e + (x+y))

private theorem edge_step (x y e : ℕ) (a : EdgeLines x y e) (b : EdgeLines y x e) :
    EdgeLines x (x+2*y) (x+e) ∧ EdgeLines (x+2*y) x (x+e) := by
  unfold EdgeLines at a b ⊢
  rcases a with ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, _, _⟩
  rcases b with ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, _, _⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem full_edge_count (d : ℕ) : 2*F (2^d) = d*2^d := by
  have h := F_complement d (2^d) le_rfl
  rw [Nat.sub_self, F_zero] at h
  omega

/-- The complete piecewise bound, applied to both a set and its complement. -/
theorem F_edge_lines (d x y : ℕ) (size : x+y = 2^d) :
    ∃ e, d*x = 2*F x + e ∧ d*y = 2*F y + e ∧
      EdgeLines x y e ∧ EdgeLines y x e := by
  induction d generalizing x y with
  | zero =>
    rw [pow_zero] at size
    rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨0, by simp [EdgeLines]⟩
  | succ d ih =>
    have step : ∀ a b : ℕ, a+b = 2^d → ∃ e,
        (d+1)*a = 2*F a + e ∧ (d+1)*(a+2*b) = 2*F (a+2*b)+e ∧
        EdgeLines a (a+2*b) e ∧ EdgeLines (a+2*b) a e := by
      intro a b hab
      obtain ⟨e,ha,hb,ea,eb⟩ := ih a b hab
      refine ⟨a+e, by rw [Nat.succ_mul]; omega, ?_, edge_step a b e ea eb⟩
      have full := full_edge_count d
      rw [show a+2*b = 2^d+b by omega, F_pow_add d b (by omega), Nat.succ_mul,
        Nat.mul_add]
      omega
    rw [pow_succ] at size
    by_cases small : x ≤ 2^d
    · rw [show y = x+2*(2^d-x) by omega]
      exact step _ _ (by omega)
    · obtain ⟨e,hy,hx,ey,ex⟩ := step y (2^d-y) (by omega)
      rw [show x = y+2*(2^d-y) by omega]
      exact ⟨e,hx,hy,ex,ey⟩

/-- The sum of binary digits below j is at most j²/4. -/
theorem F_quarter (j : ℕ) : 4 * F j ≤ j*j := by
  by_cases small : j ≤ 1
  · rw [F, ite_eq_left small]
    omega
  obtain ⟨x,hx|hx⟩ := (show ∃ x, j = 2*x ∨ j = 2*x+1 from ⟨j/2, by omega⟩)
  · subst j
    rw [F_even]
    by_cases low : x = 1
    · simp [low]
    have b : 2 ≤ x := by omega
    nlinarith [F_quarter x]
  · subst j
    rw [F_odd]
    have b : 1 ≤ x := by omega
    nlinarith [F_quarter x, F_quarter (x+1)]
termination_by j
decreasing_by all_goals omega

end Frankl
