module

public import Frankl.EdgeMoment

/-!
# An explicit sufficient margin for negative definiteness on a system of slots
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma arithmetic {D F t C c m W A E Q S : ℝ}
    (d : 1 ≤ D) (f : 1 ≤ F) (l : 0 < c) (n : 0 < m)
    (g : C+3+(2*C+4)/c < W)
    (a : A ≤ m+m/F) (b : E ≤ t*A+C*m)
    (u : S ≤ 2*(C*D*m)+2*A)
    (h : Q ≤ -(F+W)*m + (F+1-t)*A + E) :
    c*D*Q + S < 0 := by
  have y : 0 < F := by linarith only [f]
  have i : A ≤ 2*m := by linarith only [a,div_le_self n.le f]
  have j := mul_le_mul_of_nonneg_left a y.le
  rw [mul_add,mul_div_cancel₀ _ y.ne'] at j
  have p : Q ≤ -(W-C-3)*m := by linarith only [h,j,i,b]
  have e : (2*C+4) < (W-C-3)*c := (div_lt_iff₀ l).mp (by linarith only [g])
  have w := mul_lt_mul_of_pos_right e (mul_pos (show 0 < D by linarith only [d]) n)
  linarith only [w,mul_le_mul_of_nonneg_left p
    (mul_nonneg l.le (by linarith only [d] : 0 ≤ D)),u,i,mul_le_mul_of_nonneg_right d n.le]



variable {β γ : Type*} [DecidableEq β] {L : Finset β} {T : Finset γ}
  {M : β → β → ℝ} {N : β → γ → ℝ} {J w e : β → ℝ} {D F t m C c W : ℝ}

theorem negative (v : Factors L T M N J) (eq : e = residual L M D w)
    (d : 1 ≤ D) (f : 1 ≤ F) (l : 0 < c) (n : 0 < m)
    (j : ∀ i ∈ L, |F-D-J i+t| ≤ 1) (g : C+3+(2*C+4)/c < W)
    (a : squares e L ≤ m+m/F) (b : squares (outSum L N e) T ≤ t*squares e L+C*m)
    (u : squares (miss L T N t e) L ≤ C*D*m)
    (h : F^2*quadratic L M D w ≤ -(F+W)*m)
    (x : HasGap L M D (c*D) (shifted L M D F w))
    (p : 0 < squares (shifted L M D F w) L)
    (y : β → ℝ) (s : 0 < squares y L) : quadratic L M D y < 0 := by
  refine negative_of_gap v.symmetric (mul_pos l (by linarith only [d])) x p ?_ s
  refine arithmetic d f l n g a b ?_ ?_
  · linarith only [v.norm eq j,u]
  linarith only [v.energy eq j,h]

theorem obstruction [Infinite α] {π : α → β} {r : ℕ} {b₀ x d₀ : ℝ}
    (ne : V.Nonempty) (cv : Covers V P L M π)
    (z : P ⊆ V.powerset) (uf : Uniform P r) (rz : 0 < r)
    (v : Factors L T M N J) (eq : e = residual L M (den r) w)
    (d : 1 ≤ den r) (f : 1 ≤ F) (l : 0 < c) (n : 0 < m)
    (j : ∀ i ∈ L, |F-den r-J i+t| ≤ 1) (g : C+3+(2*C+4)/c < W)
    (a : squares e L ≤ m+m/F) (b : squares (outSum L N e) T ≤ t*squares e L+C*m)
    (u : squares (miss L T N t e) L ≤ C*den r*m)
    (h : F^2*quadratic L M (den r) w ≤ -(F+W)*m)
    (ma : ∀ i ∈ L, ∀ j ∈ L, 0 ≤ M i j)
    (row : ∀ i ∈ L, ∑ j ∈ L, M i j ≤ d₀) (dp : 0 < d₀)
    (bp : 0 ≤ b₀) (cuts : BoundCuts L M b₀)
    (xp : 0 < x) (rate : 4*d₀*(c*den r+d₀-den r) ≤ b₀^2)
    (center : ∀ i ∈ L, 2*|x-shifted L M (den r) F w i| ≤ x) :
    ¬Pass V P ∧ ¬FC V P := by
  obtain ⟨i,hi⟩ := ne
  have y := cv.1 i hi
  have q : 0 < shifted L M (den r) F w (π i) :=
    by linarith only [xp,center _ y,le_abs_self (x-shifted L M (den r) F w (π i))]
  refine cover_nonFC ⟨i,hi⟩ cv z uf rz (negative v eq d f l n j g a b u h
    (cut_gap ⟨_,y⟩ v.symmetric ma row dp bp cuts xp center rate) ?_)
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨_,y,sq_pos_of_ne_zero q.ne'⟩


end Frankl.TwoRounds
