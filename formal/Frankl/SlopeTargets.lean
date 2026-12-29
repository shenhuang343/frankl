module

public import Frankl.DerivativeProfile

/-!
# Piecewise column prices and the small-direction comparison
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d q y z : ℝ}

/-- Thirty times the price when the column count divided by the face size is x. -/
noncomputable def price (x : ℝ) := min 30 (max (9+48*x) (72*x))

lemma price_mono : Monotone price := by
  intro a b u
  exact min_le_min le_rfl (max_le_max (by linarith only [u]) (by linarith only [u]))

lemma price_floor (l : 5/18 ≤ h) : 67/3 ≤ price h := by
  refine le_min (by norm_num) (le_max_of_le_left ?_)
  linarith only [l]

lemma price_low (l : h ≤ 3/8) : price h = 9+48*h := by
  rw [price,max_eq_left (by linarith only [l]),min_eq_right (by linarith only [l])]

lemma price_middle (l : 3/8 ≤ h) (u : h ≤ 5/12) : price h = 72*h := by
  rw [price,max_eq_right (by linarith only [l]),min_eq_right (by linarith only [u])]

lemma price_high (l : 5/12 ≤ h) : price h = 30 := by
  exact min_eq_left (le_max_of_le_right (by linarith only [l]))

lemma remainder (l : 5/18 ≤ h) (u : h ≤ 2/3) :
    price h - 48*h ≤ 10 ∧
    5/6 ≤ 2*h*(17-24*h)-(price h-48*h)/2 := by
  rcases le_total h (3/8) with a|a
  · rw [price_low a]
    constructor
    · linarith only
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr a),l]
  rcases le_total h (5/12) with b|b
  · rw [price_middle a b]
    constructor
    · linarith only [b]
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),b]
  rw [price_high b]
  constructor
  · linarith only [b]
  linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr u),b]

def core (h s d y : ℝ) := (17-24*h)*s + 3*y - 12*d + 24*d^2

structure Short (h s d y q : ℝ) : Prop where
  regular : core h s d y ≤ (q-48*h)*(1-h)
  raised : core h s d y + (1-12*(h-d))*d ≤ (q-48*h)*(1-h)
  least : 67*s+(23-108*(h-d))*d ≤ 3*q*(1-h)
  proper : d < 1/2

lemma small_direction (l : 5/18 ≤ h) (u : h ≤ 2/3)
    (k : Shape h s t d) (a : Admissible (2*d) y)
    (g : 4*h*(1-h)+y/4-d+2*d^2 ≤ s+2*t) (v : d ≤ 1/6) :
    (price h-48*h)*(1-h) < core h s d y := by
  have b := a.small (by linarith only [v])
  have e : 2*h*(1-h)+d^2 ≤ (1/2+d)*s := by linarith only [k.max_bound,g,b]
  have c : 0 ≤ 17-24*h := by linarith only [u]
  have n : 0 ≤ 1-h := by linarith only [u]
  have w : 30*(1-h)+1/3 ≤ 17-24*h+24*(1/2+d) := by linarith only [l,k.nonneg]
  obtain ⟨m,r⟩ := remainder l u
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1/2+d by linarith only [k.nonneg])
  unfold core
  linarith only [mul_le_mul_of_nonneg_left e c,
    mul_le_mul_of_nonneg_right b (by linarith only [k.nonneg] : 0 ≤ 1/2+d),
    mul_le_mul_of_nonneg_right r n,
    mul_le_mul_of_nonneg_right m (mul_nonneg n k.nonneg),
    mul_le_mul_of_nonneg_right w (sq_nonneg d),
    mul_le_mul_of_nonneg_right (show 1/3 ≤ 1-h by linarith only [u]) (sq_nonneg (d-1/6)),
    sq_nonneg (31*d-5)]

end Frankl.SharpFC
