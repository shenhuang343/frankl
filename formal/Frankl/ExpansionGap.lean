module

public import Frankl.MedianCut

/-!
# A spectral gap on the orthogonal complement of a nearly constant vector
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M : α → α → ℝ} {f v : α → ℝ} {b d D c x : ℝ}

lemma centered_term (y t v : ℝ) (p : 0 < x) (h : 2*|x-v| ≤ x) :
    x*y^2 - 4*t*y*v ≤ 2*x*(y-t)^2 := by
  have a : 4*t*y*(x-v) ≤ 2 * |t| * |y| * x := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg t) (abs_nonneg y))]
  have e := sq_nonneg (|t|-|y|)
  rw [sub_sq,sq_abs,sq_abs] at e
  linarith only [a,mul_nonneg p.le e,mul_nonneg p.le (sq_nonneg t)]

omit [DecidableEq α] in
lemma centered_half (p : 0 < x) (h : ∀ i ∈ V, 2*|x-v i| ≤ x)
    (a : productSum V f v = 0) (t : ℝ) :
    squares f V ≤ 2*squares (fun i => f i-t) V := by
  have z := sum_le_sum (s:=V) fun i hi => centered_term (f i) t (v i) p (h i hi)
  simp only [sum_sub_distrib,mul_assoc,← mul_sum] at z
  rw [show ∑ i ∈ V, f i*v i = 0 from a] at z
  apply le_of_mul_le_mul_left _ p
  unfold squares
  linarith only [z]

omit [DecidableEq α] in
lemma laplace_bound (p : SelfAdjointOn V M) (w : ∀ i ∈ V, ∑ j ∈ V, M i j ≤ d)
    (D : ℝ) (f : α → ℝ) :
    2*quadratic V M D f + dirichlet V M f ≤ 2*(d-D)*squares f V := by
  have l : dirichlet V M f + 2*productSum V f (applyTo V M f) =
      ∑ i ∈ V, ∑ j ∈ V, M i j*(f i^2+f j^2) := by
    simp only [dirichlet,productSum,applyTo,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [quad_sub]
  linarith only [l,weighted_ends p w f]

theorem cut_gap (u : V.Nonempty) (p : SelfAdjointOn V M)
    (m : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ M i j)
    (w : ∀ i ∈ V, ∑ j ∈ V, M i j ≤ d) (g : 0 < d) (r : 0 ≤ b)
    (z : BoundCuts V M b) (l : 0 < x) (h : ∀ i ∈ V, 2*|x-v i| ≤ x)
    (a : 4*d*(c+d-D) ≤ b^2) : HasGap V M D c v := by
  intro f y
  obtain ⟨t,e⟩ := median_gap u p m w g r z f
  have q := mul_le_mul_of_nonneg_left (centered_half l h y t) (sq_nonneg b)
  have j := mul_le_mul_of_nonneg_right a (show 0 ≤ squares f V from
    sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ g
  linarith only [mul_le_mul_of_nonneg_left (laplace_bound p w D f) g.le,e,q,j]



theorem cut_obstruction [Infinite α] {β : Type*} [DecidableEq β] {L : Finset β}
    {M : β → β → ℝ} {π : α → β} {r : ℕ} {w : β → ℝ}
    (u : V.Nonempty) (s : Covers V P L M π)
    (p : P ⊆ V.powerset) (a : Uniform P r) (z : 0 < r)
    (t : SelfAdjointOn L M) (m : ∀ i ∈ L, ∀ j ∈ L, 0 ≤ M i j)
    (j : ∀ i ∈ L, ∑ k ∈ L, M i k ≤ d) (d0 : 0 < d) (b0 : 0 ≤ b)
    (g : BoundCuts L M b) (l : 0 < x) (h : ∀ i ∈ L, 2*|x-applyTo L M w i| ≤ x)
    (c0 : 0 < c) (y : 4*d*(c+d-den r) ≤ b^2)
    (n : let e := residual L M (den r) w
         c*((den r)^2*quadratic L M (den r) w + den r*squares e L +
           productSum L e (applyTo L M e)) + squares (applyTo L M e) L < 0) :
    ¬Pass V P ∧ ¬FC V P := by
  obtain ⟨i,hi⟩ := u
  have v := s.1 i hi
  have e : 0 < applyTo L M w (π i) := by
    linarith only [l,h _ v,le_abs_self (x-applyTo L M w (π i))]
  refine residual_obstruction ⟨i,hi⟩ s p a z t c0
    (cut_gap ⟨_,v⟩ t m j d0 b0 g l h y) ?_ n
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨_,v,sq_pos_of_ne_zero e.ne'⟩


end Frankl.DegreeBound
