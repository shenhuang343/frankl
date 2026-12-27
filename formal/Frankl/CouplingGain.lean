module
public import Frankl.CouplingVariation

/-!
# Compensation for nonclosed uniform model factors

The two conditional laws may differ. The reference table moves one
third of each witness diagonal mass to the two off-diagonal cells.
Each loss in this file is measured in nats.
-/
@[expose] public section
noncomputable section
namespace Frankl.CouplingGain
open Real Finset

theorem split {p : ℝ} (hp : 0 < p) :
    2*p*log p - 3*(2*p/3)*log (2*p/3) = 2*p*log (3/2) := by
  rw [show 2*p/3=p/(3/2) by ring,log_div hp.ne' (by norm_num)]
  ring

/-- Addition to a cell whose reference mass is at most 1/n.
The bound includes cells outside the reference support. -/
theorem add_any {n p s : ℝ} (hn : 0 < n) (hp : 0 ≤ p)
    (cap : p ≤ 1/n) (hs : 0 ≤ s) :
    -p*log p + (p+s)*log (p+s) ≤ (1-log n)*s + n*s^2/2 := by
  rcases hp.eq_or_lt with hz|hp
  · subst p
    rcases hs.eq_or_lt with hz|hs
    · subst s; simp
    have b := log_le_sub_one_of_pos (show 0 < n*s/2 by positivity)
    rw [log_div (by positivity) (by norm_num),log_mul hn.ne' hs.ne'] at b
    have k := mul_le_mul_of_nonneg_left b hs.le
    simp only [neg_zero,zero_mul,zero_add]
    linarith only [k, mul_le_mul_of_nonneg_right (le_of_lt log_two_lt_d9) hs.le,hs]
  let f := fun t : ℝ => (p+t)*log (p+t)-(1-log n)*t-n*t^2/2
  have der (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (log (n*(p+t))-n*t) t := by
    have hv : 0 < p+t := by linarith
    have X := hasDerivAt_id' t
    have Y := X.const_add p
    have D := ((Y.mul (Y.log hv.ne')).sub (X.const_mul (1-log n))).sub
      (((X.pow 2).const_mul n).div_const 2)
    convert D using 1
    rw [log_mul hn.ne' hv.ne']
    field_simp
    ring
  have m : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t h => (der t h).continuousAt.continuousWithinAt
    · exact fun t h => (der t (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro t h
      have u : 0 ≤ t := interior_subset h
      rw [(der t u).deriv]
      linarith only [log_le_sub_one_of_pos
          (mul_pos hn (show 0 < p+t by linarith)), (le_div_iff₀ hn).mp cap]
  have k := m Set.self_mem_Ici hs hs
  simp only [f, add_zero] at k
  linarith only [k]

theorem both_arms {r s d e : ℝ} (a : 2*r^2 ≤ d) (b : 2*s^2 ≤ e) :
    (r+s)^2 ≤ d+e := by linarith only [a,b,sq_nonneg (r-s)]

theorem mass_shift {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (_u : x ≤ 1) (v : y ≤ 1) :
    (1-(1-x)*(1-y))^2 ≤ 2*(x^2+y^2) := by
  have p : 0 ≤ 1-(1-x)*(1-y) :=
    by linarith only [mul_nonneg a (sub_nonneg.mpr v),b]
  have h : 1-(1-x)*(1-y) ≤ x+y := by nlinarith
  linarith only [sq_le_sq' (show -(x+y) ≤ 1-(1-x)*(1-y) by linarith) h,
    sq_nonneg (x-y)]

/-- t = k/n, d is the sum of the two divergences. r is the removed
mass from the 3k smaller output cells. -/
theorem different_histories {n t d r loss : ℝ}
    (hn : n ≤ 15) (ht : 0 ≤ t) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (early : r^2 ≤ 8*t*d)
    (budget : loss ≤ log (3/2)*r + 4*d+n*d/2) :
    0.71*t-15*d ≤ 2*t*log (3/2)-loss := by
  have lo : (0.405:ℝ) ≤ log (3/2) := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9,log_three_gt_d9]
  have hi : log (3/2) ≤ (0.406:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9,log_three_lt_d9]
  have k : 0.406*r ≤ 0.1*t+3.5*d := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [early,sq_nonneg (0.1*t-3.5*d),mul_nonneg ht hd]
  linarith only [budget,k,mul_le_mul_of_nonneg_left lo ht,
    mul_le_mul_of_nonneg_right hi hr,mul_le_mul_of_nonneg_right hn hd]

end Frankl.CouplingGain
