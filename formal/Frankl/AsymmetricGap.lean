module

public import Frankl.CommonBinary
public import Frankl.InsideDensity

/-!
# Entropy cost of approximating a downset by a cube
-/

@[expose] public section
namespace Frankl.AverageGap
open Finset LocalWeights Real CommonBinary

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def lg (x : ℝ) := log x / log 2

lemma pivot : (22:ℝ)/25 ≤ h (3/10) := by
  have t := log_le_log (by positivity)
    (by norm_num : (2:ℝ)^44 * 3^15 * 7^35 ≤ 10^50)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at t
  unfold h
  apply (le_div_iff₀ ln).mpr
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog_def,neg_mul]
  rw [show (1:ℝ) - 3/10 = 7/10 by norm_num,
    log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num)]
  push_cast at t
  linarith

lemma lower_chord {p : ℝ} (l : 0 ≤ p) (u : p ≤ 3/10) : 88*p ≤ 30*h p := by
  have t := chord (x := 3/10) (y := 0) (by norm_num) (by norm_num)
    (show 0 ≤ 10*p/3 by linarith) (show 0 ≤ 1-10*p/3 by linarith) (by ring)
  rw [h0,mul_zero,add_zero,add_zero,show 10*p/3*(3/10)=p by ring] at t
  linarith [mul_le_mul_of_nonneg_left pivot l]

lemma upper_chord {p : ℝ} (l : 3/10 ≤ p) (u : p ≤ 1/2) : 21+18*p ≤ 30*h p := by
  have t := chord (x := 3/10) (y := 1/2) (by norm_num) (by norm_num)
    (show 0 ≤ 5/2-5*p by linarith) (show 0 ≤ 5*p-3/2 by linarith) (by ring)
  rw [half,show (5/2-5*p)*(3/10)+(5*p-3/2)*(1/2)=p by ring] at t
  linarith [mul_le_mul_of_nonneg_left pivot (show 0 ≤ 5/2-5*p by linarith)]

lemma scaled_h {a b : ℝ} (pos : 0 < a+b) :
    (a+b)*h (b/(a+b)) = (a+b)*lg (a+b)-a*lg a-b*lg b := by
  unfold h lg
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog_def,neg_mul]
  rw [show 1-b/(a+b) = a/(a+b) by field_simp; ring,
      ← mul_div_assoc, mul_add, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc (a+b) (a/(a+b)),
      mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne',
      logratio pos, logratio pos]
  ring

lemma split_price {a b : ℝ} (l : 0 ≤ b) (u : b ≤ a) :
    7*min (4*b) (3*(a-b)) ≤ 30*((a+b)*lg (a+b)-a*lg a-b*lg b-2*b) := by
  by_cases pos : 0 < a+b
  · rw [← scaled_h pos]
    rcases le_total (b/(a+b)) (3/10) with p|p
    · have t := lower_chord (div_nonneg l pos.le) p
      have z := mul_le_mul_of_nonneg_left t pos.le
      rw [← mul_assoc,mul_comm (a+b) 88,mul_assoc,mul_div_cancel₀ _ pos.ne'] at z
      linarith [min_le_left (4*b) (3*(a-b))]
    have t := upper_chord p ((div_le_iff₀ pos).mpr (by linarith))
    have z := mul_le_mul_of_nonneg_left t pos.le
    rw [mul_add,← mul_assoc (a+b) 18,mul_comm (a+b) 18,mul_assoc 18,
      mul_div_cancel₀ _ pos.ne'] at z
    linarith [min_le_right (4*b) (3*(a-b))]
  have ha : a = 0 := by linarith
  have hb : b = 0 := by linarith
  simp [ha,hb]

end Frankl.AverageGap
