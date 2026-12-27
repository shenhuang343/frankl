module
public import Frankl.GoldenCurve

/-!
# Three logarithms at a rational tangent point
-/
@[expose] public section
noncomputable section
namespace Frankl.Golden
open Real

def t : ℝ := 0.440962734457241552

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem log_t :
    -0.81879490947034863956234020 ≤ log t ∧ log t ≤ -0.81879490947034863956234019 := by
  have a := sum_range_le_log_div (x := (34939829096422403 / 90060170903577597:ℝ)) (by norm_num) (by norm_num) 35
  have b := log_div_le_sum_range_add (x := (34939829096422403 / 90060170903577597:ℝ)) (by norm_num) (by norm_num) 35
  have e : (1+(34939829096422403 / 90060170903577597:ℝ))/(1-(34939829096422403 / 90060170903577597:ℝ)) = t⁻¹ := by norm_num [t]
  rw [e,log_inv] at a b
  norm_num [Finset.sum_range_succ] at a b
  constructor <;> linarith only [a,b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem log_left :
    -0.58153914339292992475655233 ≤ log (1-t) ∧ log (1-t) ≤ -0.58153914339292992475655232 := by
  have a := sum_range_le_log_div (x := (27560170903577597 / 97439829096422403:ℝ)) (by norm_num) (by norm_num) 27
  have b := log_div_le_sum_range_add (x := (27560170903577597 / 97439829096422403:ℝ)) (by norm_num) (by norm_num) 27
  have e : (1+(27560170903577597 / 97439829096422403:ℝ))/(1-(27560170903577597 / 97439829096422403:ℝ)) = (1-t)⁻¹ := by norm_num [t]
  rw [e,log_inv] at a b
  norm_num [Finset.sum_range_succ] at a b
  constructor <;> linarith only [a,b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem log_right :
    0.36531145579280015744896207 ≤ log (1+t) ∧ log (1+t) ≤ 0.36531145579280015744896208 := by
  have a := sum_range_le_log_div (x := (27560170903577597 / 152560170903577597:ℝ)) (by norm_num) (by norm_num) 19
  have b := log_div_le_sum_range_add (x := (27560170903577597 / 152560170903577597:ℝ)) (by norm_num) (by norm_num) 19
  have e : (1+(27560170903577597 / 152560170903577597:ℝ))/(1-(27560170903577597 / 152560170903577597:ℝ)) = (1+t) := by norm_num [t]
  rw [e] at a b
  norm_num [Finset.sum_range_succ] at a b
  constructor <;> linarith only [a,b]

end Frankl.Golden
