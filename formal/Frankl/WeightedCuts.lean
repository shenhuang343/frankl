module

public import Frankl.LargeCuts

/-!
# A weighted lower bound for the cost of a large cut
-/

@[expose] public section
namespace Frankl.DenseFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M a d s t : ℝ}

/-- Here M is the size of the face, a the size of the cut and d
the number of prescribed rows containing the missing coordinate. -/
lemma linear_terms (h : 0 ≤ a) (v : d ≤ M-a)
    (small : 16*(M-a) ≤ 7*M → 5*M ≤ 8*s)
    (big : 7*M ≤ 16*(M-a) → 3*M-4*(M-a) ≤ 2*s ∧ a ≤ s) :
    (5*M+16*d)*a ≤ (8*a+max (16*d-7*M) 0)*s + 16*(M-a)*a := by
  rcases le_total (16*(M-a)) (7*M) with hi|hi
  · rw [max_eq_right (by linarith only [v,hi])]
    linarith only [mul_le_mul_of_nonneg_right (small hi) h,mul_le_mul_of_nonneg_right v h]
  obtain ⟨b,c⟩ := big hi
  have x := mul_le_mul_of_nonneg_left c (le_max_right (16*d-7*M) 0)
  have y := mul_le_mul_of_nonneg_right (le_max_left (16*d-7*M) 0) h
  linarith only [x,y,mul_le_mul_of_nonneg_right b h]

lemma combine (h : 0 ≤ a) (v : d ≤ M-a)
    (small : 16*(M-a) ≤ 7*M → 5*M ≤ 8*s)
    (big : 7*M ≤ 16*(M-a) → 3*M-4*(M-a) ≤ 2*s ∧ a ≤ s)
    (quad : 4*(M-a)*a ≤ M*s+2*t) :
    (5*M+16*d)*a ≤ (4*M+8*a+max (16*d-7*M) 0)*s + 8*t := by
  linarith only [linear_terms h v small big,quad]

theorem weighted (a : A ⊆ V.powerset) (r : Rising V A)
    (lo : 7*(2:ℝ)^#V ≤ 24*d) (v : d ≤ (2:ℝ)^#V - #A)
    (q : α → ℝ)
    (w : ∀ j ∈ V, 4*(2:ℝ)^#V + 8*#A + max (16*d - 7*(2:ℝ)^#V) 0 +
      8*mark j A ≤ q j) :
    (5*(2:ℝ)^#V+16*d)*#A ≤ cost V q A := by
  obtain ⟨s,b⟩ := mark_lines a r (by linarith only [lo,v])
  rw [cost_eq a r,score]
  refine (combine (Nat.cast_nonneg _) v s b (second_moment a r)).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (w j hj) (mark_nonneg a r hj))

end Frankl.DenseFC
