module

public import Frankl.Tilt

/-!
# Normalization in the presence of fractional marks

The upper and lower estimates apply to all positive integral powers.
The base distribution may be any finite probability measure.
-/

@[expose] public section
noncomputable section
namespace Frankl.Window
open Finset

def slope (n : ℕ) (t : ℝ) := t^n*(1+n*(1-t))

lemma step (n : ℕ) (t : ℝ) :
    slope (n+1) t = slope n t - (n+1 : ℝ)*t^n*(1-t)^2 := by
  simp only [slope, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

lemma decreasing (n : ℕ) {t : ℝ} (h : 0 ≤ t) :
    slope (n+1) t ≤ slope n t := by
  rw [step]
  exact sub_le_self _ (by positivity)

lemma one (n : ℕ) {t : ℝ} (h : 0 ≤ t) : slope n t ≤ 1 := by
  induction n with
  | zero => simp [slope]
  | succ n ih => exact (decreasing n h).trans ih

lemma twice (n : ℕ) {t : ℝ} (h : 0 ≤ t) : slope (n+1) t ≤ 2*t := by
  induction n with
  | zero => simp only [slope,zero_add,Nat.cast_one,pow_one]; nlinarith
  | succ n ih => exact (decreasing (n+1) h).trans ih

lemma marked (n : ℕ) {t r : ℝ} (h : 0 ≤ t) (hr : 0 ≤ r) (hu : r ≤ 1) :
    slope (n+1) t ≤ (1-r)+2*r*t := by
  have h₁ := mul_le_mul_of_nonneg_left (one (n+1) h) (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_left (twice n h) hr
  linarith only [h₁,h₂]

lemma tangent (n : ℕ) {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    (n+1 : ℝ)*v^n*y - n*v^(n+1) ≤ y^(n+1) := by
  rcases hy.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_pow (Nat.succ_ne_zero n)]
    exact sub_nonpos.mpr (by positivity)
  have hh := one n (div_nonneg hv h.le)
  unfold slope at hh
  rw [div_pow] at hh
  field_simp at hh
  rw [pow_succ,pow_succ]
  linarith only [hh]

lemma scaled (n : ℕ) {y v : ℝ} (hv : 0 < v) :
    v^(n+1) * slope (n+1) (y/v) =
      y^(n+1) + (n+1 : ℝ)/v * (y^(n+1)*v-y^(n+1)*y) := by
  simp only [slope, Nat.cast_add, Nat.cast_one,div_pow]
  field_simp

variable {Ω : Type*} [Fintype Ω] (u y r : Ω → ℝ) (n : ℕ) {v e θ : ℝ}
    (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = 1)
    (hy : ∀ i, 0 ≤ y i) (hr : ∀ i, 0 ≤ r i) (hm : ∀ i, r i ≤ 1)
    (mass : θ ≤ ∑ i, u i*r i) (budget : ∑ i, u i*r i*y i ≤ e)

include hu ht hy hr hm mass budget

theorem upper (hv : 0 < v)
    (avg : ∑ i, u i*y i^(n+1)*y i = (∑ i, u i*y i^(n+1))*v) :
    (∑ i, u i*y i^(n+1)) ≤ v^(n+1)*(1-θ+2*e/v) := by
  have localBound (i : Ω) :
      u i*y i^(n+1)+ (n+1 : ℝ)/v*(u i*y i^(n+1)*v-u i*y i^(n+1)*y i) ≤
        v^(n+1)*(u i-u i*r i+2/v*(u i*r i*y i)) := by
    have h := mul_le_mul_of_nonneg_left
      (marked n (div_nonneg (hy i) hv.le) (hr i) (hm i))
      (show 0 ≤ v^(n+1) by positivity)
    rw [scaled n hv] at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [mul_le_mul_of_nonneg_left h (hu i)]
  have hs := sum_le_sum (s := univ) fun i _ => localBound i
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul,ht,avg,
    sub_self,mul_zero,add_zero] at hs
  refine hs.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_div_right_comm]
  exact add_le_add (sub_le_sub_left mass 1) (mul_le_mul_of_nonneg_left budget (by positivity))

theorem lower {b : ℝ} (hb : 0 ≤ b)
    (avoid : (1-θ)*b+e ≤ ∑ i, u i*y i) :
    (1-θ)*b^(n+1) ≤ ∑ i, u i*y i^(n+1) := by
  have localBound (i : Ω) :
      (n+1 : ℝ)*b^n*(u i*y i-u i*r i*y i) -
        (n : ℝ)*b^(n+1)*(u i-u i*r i) ≤ u i*y i^(n+1) := by
    have h := mul_le_mul_of_nonneg_left (tangent n (hy i) hb)
      (mul_nonneg (hu i) (sub_nonneg.mpr (hm i)))
    have hh := mul_nonneg (mul_nonneg (hu i) (hr i)) (pow_nonneg (hy i) (n+1))
    linarith only [h,hh]
  have hs := sum_le_sum (s := univ) fun i _ => localBound i
  simp only [sum_sub_distrib,← mul_sum,ht] at hs
  have h₁ := mul_le_mul_of_nonneg_left
    (show (1-θ)*b ≤ (∑ i, u i*y i) - ∑ i, u i*r i*y i by linarith only [avoid,budget])
    (show 0 ≤ (n+1 : ℝ)*b^n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left mass 1)
    (show 0 ≤ (n : ℝ)*b^(n+1) by positivity)
  refine le_trans ?_ hs
  rw [pow_succ b] at h₂ ⊢
  linarith only [h₁,h₂]

omit hu ht hy hr hm mass budget in
lemma frequency {b e v : ℝ} (hb : 2/5 ≤ b) (hb' : b < 1)
    (he : 0 ≤ e) (hv : 0 ≤ v)
    (hr : (1-e)*(1-b)^(n+1) ≤ (1+8*e*(1-b))*v^(n+1)) :
    1-v ≤ b+5*e := by
  rcases le_total (1-b) v with h|h
  · linarith
  have ht : 0 < 1-b := by linarith
  have hpow : v^n ≤ (1-b)^n := by gcongr
  have h₁ : 0 ≤ (1+8*e*(1-b))*v := by positivity
  have h₂ : (1-e)*(1-b) ≤ (1+8*e*(1-b))*v := by
    apply le_of_mul_le_mul_right _ (show 0 < (1-b)^n by positivity)
    rw [pow_succ,pow_succ] at hr
    linarith only [hr,mul_le_mul_of_nonneg_left hpow h₁]
  have m : (1-b)*v ≤ 9/25 := by
    exact mul_le_mul (show 1-b ≤ 3/5 by linarith) (show v ≤ 3/5 by linarith) hv (by norm_num) |>.trans (by norm_num)
  have t := mul_le_mul_of_nonneg_left m he
  have u := mul_le_mul_of_nonneg_left hb he
  linarith only [h₂,t,u,he]

end Frankl.Window
