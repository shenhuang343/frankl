module

public import Frankl.BlockTrace

/-!
# The all-size bound on the number of rows for a given block rank

The inputs to the last reductions are the trace moment, the output
cost and the scalar entropy comparisons. Logs in the paper are in bits.
-/

@[expose] public section
noncomputable section
namespace Frankl.BlockRate
open Finset

/-- The conditional-entropy deficit away from mean one half, using the
inequality at one half on the independently thinned forecasts. -/
theorem thin {e d k t : ℝ} (kt : 3/16 ≤ k) (ku : k ≤ 1/5)
    (tl : 1/2 ≤ t) (tu : t ≤ 1) (gold : d ≤ e/5)
    (half : t^2*d + t*(1-t)*e ≤ k - (1-t*e)/8) :
    d ≤ k - (1-e)/8 := by
  by_cases h : e ≤ 1/2
  · linarith
  have a : (1+t)*(k-1/8) ≤ (7/8)*t*e := by
    have ht : 1/4 ≤ t*e := by nlinarith
    linarith only [ht,mul_le_mul tu (show k-1/8 ≤ 3/40 by linarith)
          (show 0 ≤ k-1/8 by linarith) (by norm_num : (0:ℝ) ≤ 1), ku]
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by nlinarith)
  linarith only [half,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr tu)]

/-- Summation of the affine entropy bound. -/
theorem combine {I : Type*} [Fintype I] (d e : I → ℝ) {k : ℝ}
    (step : ∀ i, d i ≤ k - (1-e i)/8) :
    ∑ i, d i ≤ Fintype.card I * k - ((Fintype.card I : ℝ)-∑ i, e i)/8 := by
  have h := sum_le_sum (s := univ) fun i _ => step i
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← sum_div] using h

/-- L = r*t, A = r*(t-y). The loss in the flag inequality is bounded
by L*g + (L-A). Its other term is the residual mass times r. -/
theorem reduce {r t y D g V C : ℝ} (hr : 0 < r)
    (variance : (r+1)*(r*(t-y))^2 ≤ r*V)
    (cost : V + C ≤ (r*t)*(r*(t-y)))
    (loss : (r*t)*D ≤ C + (r*t)*g + r*y + (r*y)*r) :
    t^2 ≤ ((2+r)*y+g-D)*t + (1+r)*y*(1-y) := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [variance,mul_le_mul_of_nonneg_left cost hr.le,
    mul_le_mul_of_nonneg_left loss hr.le]

lemma increase {r t y z g D : ℝ} (hr : 0 < r)
    (ht : 1 ≤ t) (hy : y ≤ z) (hz : z ≤ 1) :
    ((2+r)*y+g-D)*t + (1+r)*y*(1-y) ≤
    ((2+r)*z+g-D)*t + (1+r)*z*(1-z) := by
  have a : 0 ≤ (2+r)*t+(1+r)*(1-y-z) := by
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2+r by linarith),
      mul_le_mul_of_nonneg_left (show -1 ≤ 1-y-z by linarith)
        (show 0 ≤ 1+r by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr hy) a]

lemma slope {r t k g : ℝ} (hr : 0 < r) (hk : 3/16 ≤ k) (hg : 1/2 ≤ g)
    (ht : 2+g+k*r ≤ t) :
    1+r ≤ (2+r/8)*t := by
  have hb : 5/2+3/16*r ≤ t := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2+r/8 by linarith),
    sq_nonneg (r-20/3)]

theorem finite {r t y z g k V C D : ℝ} (hr : 0 < r)
    (hk : 3/16 ≤ k) (hg : 1/2 ≤ g)
    (hy : y ≤ z) (hz : z ≤ 1)
    (deficit : r*z-D ≤ k*r - (1-z)*r/8)
    (variance : (r+1)*(r*(t-y))^2 ≤ r*V)
    (cost : V+C ≤ (r*t)*(r*(t-y)))
    (loss : (r*t)*D ≤ C+(r*t)*g + r*y + (r*y)*r) :
    t ≤ 2+g+k*r := by
  by_contra! h
  have ht : 1 ≤ t := by nlinarith
  have h0 : 0 < t := by linarith
  have bound := (reduce hr variance cost loss).trans (increase hr ht hy hz)
  have u := slope hr hk hg h.le
  have hu : (1+r)*z ≤ (2+r/8)*t :=
    (mul_le_of_le_one_right (show 0 ≤ 1+r by linarith) hz).trans u
  linarith only [bound,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hz),
    mul_le_mul_of_nonneg_right deficit h0.le,mul_lt_mul_of_pos_right h h0]

theorem leading {x k y : ℝ} (hk : 0 ≤ k) (h : x ≤ k*y*(1-y)) :
    4*x ≤ k := by
  linarith only [h,mul_nonneg hk (sq_nonneg (2*y-1))]

end Frankl.BlockRate
