module

public import Frankl.Subcubes

/-!
# A sharp symmetric rate for distance from a cube
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights CommonBinary AverageGap Real

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def rate := 3*h (1/3)-2

theorem expression : rate = 3*lg 3 - 4 := by
  have q := scaled_h (a:=2) (b:=1) (by norm_num)
  rw [show (2:ℝ)+1=3 by norm_num,show lg 1 = 0 by simp [lg],
    show lg 2 = 1 by simp [lg,ln.ne']] at q
  unfold rate
  linarith

theorem rate_lower : 3/4 ≤ rate := by
  have u := log_mid
  rw [expression]
  unfold lg at *
  rw [log_div (by norm_num) (by norm_num),sub_div,div_self ln.ne'] at u
  linarith

theorem rate_upper : rate ≤ 1 := by
  unfold rate
  linarith [unit (1/3)]

lemma positive : 0 ≤ rate := by linarith [rate_lower]

lemma entropy_rate {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1/2) :
    rate * min p (1-2*p) ≤ h p - 2*p := by
  unfold rate
  by_cases g : p ≤ 1/3
  · have t := chord (x := 1/3) (y := 0) (by norm_num) (by norm_num)
      (show 0 ≤ 3*p by linarith) (show 0 ≤ 1-3*p by linarith) (by ring)
    rw [h0,mul_zero,add_zero,add_zero,show 3*p*(1/3)=p by ring] at t
    rw [min_eq_left (by linarith : p ≤ 1-2*p)]
    linarith only [t]
  have t := chord (x := 1/3) (y := 1/2) (by norm_num) (by norm_num)
    (show 0 ≤ 3-6*p by linarith) (show 0 ≤ 6*p-2 by linarith) (by ring)
  rw [half,show (3-6*p)*(1/3)+(6*p-2)*(1/2)=p by ring] at t
  rw [min_eq_right (by linarith : 1-2*p ≤ p)]
  linarith only [t]

lemma entropy_scaled {a b : ℝ} (lo : 0 ≤ b) (hi : b ≤ a) :
    rate * min b (a-b) ≤ (a+b)*lg (a+b) - a*lg a - b*lg b - 2*b := by
  by_cases p : 0 < a+b
  · have t := entropy_rate (div_nonneg lo p.le) ((div_le_iff₀ p).mpr (by linarith))
    have q := mul_le_mul_of_nonneg_left t p.le
    rw [mul_sub, scaled_h p,← mul_assoc (a+b) 2,mul_comm (a+b) 2,mul_assoc 2,
      mul_div_cancel₀ _ p.ne',mul_left_comm (a+b) rate, mul_min_of_nonneg _ _ p.le,
      mul_div_cancel₀ _ p.ne',mul_sub,mul_one,← mul_assoc (a+b) 2,
      mul_comm (a+b) 2,mul_assoc 2,mul_div_cancel₀ _ p.ne',
      show a+b-2*b=a-b by ring] at q
    exact q
  rw [show a=0 by linarith,show b=0 by linarith]
  simp

theorem face_rate {a b k : ℝ} (l : 0 ≤ k) (ha : k ≤ a) (hb : k ≤ b) :
    rate * min (min a b) (a+b-2*k) ≤ (a+b)*lg (a+b) - a*lg a - b*lg b - 2*k := by
  have dir (u v : ℝ) (x : k ≤ v) (y : v ≤ u) :
      rate * min v (u+v-2*k) ≤ (u+v)*lg (u+v) - u*lg u - v*lg v - 2*k := by
    have r := entropy_scaled (l.trans x) y
    have e : min v (u+v-2*k) ≤ min v (u-v) + 2*(v-k) := by
      rcases le_total v (u-v) with a|a
      · rw [min_eq_left a]; linarith [min_le_left v (u+v-2*k)]
      rw [min_eq_right a]; linarith [min_le_right v (u+v-2*k)]
    linarith only [r,mul_le_mul_of_nonneg_left e positive,
      mul_le_mul_of_nonneg_right rate_upper (sub_nonneg.mpr x)]
  rcases le_total b a with y|y
  · rw [min_eq_right y]
    exact dir a b hb y
  rw [min_eq_left y,add_comm a b]
  linarith only [dir b a ha y]

end Frankl.EdgeStability
