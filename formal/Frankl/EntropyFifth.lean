module

public import Frankl.TraceSteps

/-!
# Entropy charges at weight one fifth
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b q x t r u v w : ℝ}

noncomputable def fee (a b : ℝ) := 4/5*(J (a+b)-J a)+1/5*J b

lemma lower_log (h : 0 < b) (s : 0 < x) (l : x*b ≤ a) (z : t ≤ lg x) :
    t+lg b ≤ lg a := by
  have e := div_le_div_of_nonneg_right (log_le_log (by positivity) l) ln.le
  change lg (x*b) ≤ lg a at e
  rw [log_prod s h] at e
  exact (add_le_add_left z _).trans e

lemma upper_log (e : 0 ≤ a) (h : 0 < b) (s : 0 < x) (l : a ≤ x*b)
    (z : lg (1+x) ≤ t) : lg (a+b) ≤ t+lg b := by
  have d := div_le_div_of_nonneg_right (log_le_log (by positivity : 0 < a+b)
    (show a+b ≤ (1+x)*b by linarith only [l])) ln.le
  change lg (a+b) ≤ lg ((1+x)*b) at d
  rw [log_prod (by positivity) h] at d
  exact d.trans (add_le_add_left z _)

lemma six_fee (e : 0 ≤ a) (p : 0 < b) (u : a ≤ q) (v : 6*b ≤ q) :
    fee a b ≤ b*(lg q+79/100) := by
  have s := entropy_five e p u (by linarith : 5*b ≤ q)
  have z := lower_log p (by norm_num) v
    (show 137/53 ≤ lg 6 from power_lower 6 1 137 53 (by norm_num) (by decide)
      (by decide) (by decide +kernel))
  unfold fee J
  linarith only [s,mul_le_mul_of_nonneg_left z p.le,p]

lemma tiny_fee (e : 0 ≤ a) (p : 0 < b) (s : a ≤ 2*b) :
    fee a b ≤ b*(lg (2*(a+b))+79/100) := by
  have v := ratio_five e p (by linarith only [s,p])
  have y : lg b ≤ lg (a+b) := div_le_div_of_nonneg_right (log_le_log p
    (by linarith only [e])) ln.le
  have z := log_dyadic 1
  norm_num at z
  rw [log_prod (by norm_num) (by positivity),z]
  unfold fee J
  linarith only [v,mul_le_mul_of_nonneg_left y p.le,p]

lemma small_charge (e : 0 ≤ a) (p : 0 < b)
    (x0 : 0 < x) (t0 : 0 < t) (l : x*b ≤ q) (h : a ≤ t*b)
    (u0 : u ≤ lg x) (v0 : lg (1+t) ≤ v) (w0 : lg (1+1/t) ≤ w)
    (good : v/5+4/5*t*w-2/5*u ≤ 79/100) :
    fee a b ≤ b*(2/5*lg q+3/5*lg (a+b)+79/100) := by
  have d := lower_log p x0 l u0
  have f := upper_log e p t0 h v0
  have g := ratio_bound e p t0 h w0
  unfold fee J
  linarith only [g,mul_le_mul_of_nonneg_left d p.le,mul_le_mul_of_nonneg_left f p.le,
    mul_le_mul_of_nonneg_left good p.le]



theorem fifth_charge (e : 0 ≤ a) (p : 0 < b) (s : a ≤ q) (v : 3*b ≤ q) :
    fee a b ≤ b*(2/5*lg q+3/5*lg (a+b)+79/100) := by
  rcases le_or_gt a (16/5*b) with h|h
  · exact small_charge e p (by norm_num) (by norm_num) v h
      (power_lower 3 1 84 53 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 21 5 147 71 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 21 16 31 79 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)
  rcases le_or_gt a (18/5*b) with k|k
  · exact small_charge e p (by norm_num) (by norm_num) (h.le.trans s) k
      (power_lower 16 5 344 205 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 23 5 262 119 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 23 18 29 82 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)
  have l := lower_log p (by norm_num) (k.le.trans s)
    (show 316/171 ≤ lg (18/5) from
      power_lower 18 5 316 171 (by norm_num) (by decide) (by decide) (by decide +kernel))
  have u := lower_log p (by norm_num) (show 23/5*b ≤ a+b by linarith only [k])
    (show 273/124 ≤ lg (23/5) from
      power_lower 23 5 273 124 (by norm_num) (by decide) (by decide) (by decide +kernel))
  unfold fee J
  linarith only [long_charge e p s v,mul_le_mul_of_nonneg_left l p.le,
    mul_le_mul_of_nonneg_left u p.le,p]


end Frankl.WeightedGap
