module

public import Frankl.Hidden

/-!
# The two signs of the switched entropy multiplier

This covers the comparison in both analytic tails. The two scalar
lower bounds and their numerical margins remain separate hypotheses.
-/

@[expose] public section
noncomputable section
namespace Frankl.Branches
open Real
open Frankl.Collision (α)

def G (p : ℝ) := max ((p-α)/α) ((p-α)/(1-α))

lemma base : 0 < α ∧ α < 1/2 := by unfold α; norm_num

theorem low {p L d : ℝ} (hp : p ≤ α) (hd : d ≤ L) :
    G p*(L-d) ≤ 0 := by
  have h : G p ≤ 0 := by
    unfold G
    exact max_le (div_nonpos_of_nonpos_of_nonneg (by linarith) base.1.le)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [base.2]))
  exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hd)

theorem high {p L d : ℝ} (hp : α ≤ p) (hd : 0 ≤ d) :
    G p*(L-d) ≤ (p-α)*L/α := by
  have h : (p-α)/(1-α) ≤ (p-α)/α :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hp) base.1 (by linarith [base.2])
  rw [G,max_eq_left h,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : L-d ≤ L) (sub_nonneg.mpr hp)) base.1.le

theorem combined {p L d : ℝ} (h : 0 ≤ d) (hd : d ≤ L) :
    G p*(L-d) ≤ max 0 ((p-α)*L/α) := by
  rcases le_total p α with a|a
  · exact (low a hd).trans (le_max_left ..)
  · exact (high a h).trans (le_max_right ..)

/-- The bound used before the correction fails by more than 0.39
when (p - α)L = -1/2. -/
theorem regression {p L d : ℝ} (hd : 0 ≤ d) (hL : d ≤ L)
    (hp : p ≤ α) (h : (p-α)*L = -1/2) :
    (p-α)*L/α + 2/100000 + 39/100 < G p*(L-d) := by
  have hc : 0 < 1-α := by linarith [base.2]
  have h₁ : (p-α)*L/(1-α) ≤ (p-α)/(1-α)*(L-d) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left (by linarith : L-d ≤ L) (by linarith)) hc.le
  have h₂ := mul_le_mul_of_nonneg_right
    (le_max_right ((p-α)/α) ((p-α)/(1-α))) (sub_nonneg.mpr hL)
  refine lt_of_lt_of_le ?_ (h₁.trans h₂)
  rw [h]
  unfold α
  norm_num

theorem log_tangent {u s e : ℝ} (hu : 0 < u) (hs : 0 < s+e) :
    u*(1-log (α*u))-e/α ≤ s/α-u*log (s+e) := by
  have hv := mul_pos base.1 hu
  have ht := Real.log_le_sub_one_of_pos (div_pos hs hv)
  rw [log_div hs.ne' hv.ne'] at ht
  have hh := mul_le_mul_of_nonneg_left ht hu.le
  have heq : u*((s+e)/(α*u)-1) = s/α+e/α-u := by
    have ha := base.1
    field_simp
  rw [heq] at hh
  linarith only [hh]

/-- At a positive target use the logarithmic tangent. On the lower
branch it suffices for the left expression to be strictly positive. -/
theorem exclude {p L d J s e t u c a j v : ℝ}
    (hd : 0 ≤ d) (hL : d ≤ L)
    (hu : 0 < u) (hs : 0 < s+e) (hj : j ≤ J)
    (hslope : t/α ≤ u)
    (hcap : (p-α)*L+s ≤ t*J+a)
    (pos : 0 < v)
    (lower : u*(J-log (s+e))+c ≤ v)
    (margin : 0 < (u-t/α)*j+u*(1-log (α*u))-e/α+c-a/α) :
    G p*(L-d) < v := by
  rcases le_total p α with hp|hp
  · exact lt_of_le_of_lt (low hp hL) pos
  refine lt_of_le_of_lt (high hp hd) ?_
  have h₁ := div_le_div_of_nonneg_right hcap base.1.le
  rw [add_div,add_div] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hslope)
  have h₃ := log_tangent hu hs
  have h₄ : t*J/α = t/α*J := mul_div_right_comm ..
  linarith only [h₁,h₂,h₃,h₄,margin,lower]

end Frankl.Branches
