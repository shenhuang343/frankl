module

public import Frankl.PairPrices

/-!
# The boundary and squared directions cover the two principal prices
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

lemma early_weight (h : u ≤ 1/8) (b : d ≤ u) (c : v ≤ 9/32-u-d) :
    140+160*u+160*d ≤ ticket v := by
  refine le_max_of_le_right (le_min ?_ ?_)
  · linarith only [b,h]
  linarith only [c]

lemma late_weight (l : 1/8 ≤ u) (h : u ≤ 9/64) (b : d ≤ u) (a : 0 ≤ d) (c : v ≤ 9/32-u-d) :
    u*(140+160*u) + 160*(1/4-u)*d ≤ u*ticket v := by
  have t : 0 ≤ u := by linarith only [l]
  have p := le_max_right (144:ℝ) (min 180 (185-160*v))
  apply le_trans _ (mul_le_mul_of_nonneg_left p t)
  rw [mul_min_of_nonneg _ _ t,le_min_iff]
  constructor
  · linarith only [mul_nonneg (show 0 ≤ 1/4-u by linarith only [h]) (sub_nonneg.mpr b)]
  linarith only [mul_nonneg (sub_nonneg.mpr l) a,
    mul_nonneg t (sub_nonneg.mpr c)]

lemma early_bill (a : 0 ≤ u) (h : u ≤ 1/8) (e : energy u ≤ s+T) (l : 144*s ≤ x)
    (r : (140+160*u)*s + 160*T ≤ x) : 540*u ≤ x := by
  rcases le_total s (4*u) with b|b
  · linarith only [initial a h,e,r,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)]
  linarith only [b,l,a]

lemma late_bill (l : 1/8 ≤ u) (h : u ≤ 9/64) (e : energy u ≤ s+T) (p : Admissible u s)
    (r : u*(140+160*u)*s + 160*(1/4-u)*T ≤ u*x) : 540*u ≤ x := by
  have a : 0 ≤ 1/4-u := by linarith only [h]
  have b : 0 ≤ u*(140+160*u)-160*(1/4-u) := by
    linarith only [l,sq_nonneg (u-1/8)]
  have c := mul_le_mul_of_nonneg_left ((following l h).trans e) a
  have d := mul_le_mul_of_nonneg_left (above_eighth p l h) b
  have m := pow_nonneg (sub_nonneg.mpr l) 3
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith only [l])
  linarith only [c,d,m,r]

end Frankl.PairGrid
