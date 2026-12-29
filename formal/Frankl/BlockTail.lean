module

public import Frankl.BlockKnots

/-!
# Sparse increments starting at reciprocal density 39/5
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {x y t k j D E F h w a b : ℝ} {n : ℕ}

lemma log39 : 430/219 ≤ lg (39/10) :=
  power_lower 39 10 430 219 (by norm_num) (by decide) (by decide) (by decide +kernel)

lemma entry (c : Cell x y t k j D E F)
    (e : 0 ≤ a) (p : 0 < b) (low : 39/10*(a+b) ≤ 2^n) (high : 2^n ≤ 11*(a+b))
    (q : a ≤ y*b) (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ D*2^n)
    (check : D*(y+1)*(39/10) ≤ 430/219+(2+3/2-709/200-y*k)) :
    (a+b)*lg (a+b)-a*lg a+709/200*b ≤ 2*(w+b) := by
  have cap : (709/200:ℝ) ≤ 4 := by norm_num
  exact added e p c.right c.dpos q c.fee score (by norm_num) (by norm_num) low high log39 at11 check
    (by linarith only [cap,c.second])

set_option maxHeartbeats 600000 in
theorem passage (v : 0 ≤ h)
    (p : 0 < b) (e : 0 ≤ a) (cross : a*h ≤ b*2^n)
    (bound : a ≤ 11*b) (low : 39/10*(a+b) ≤ 2^n)
    (high : 2^n ≤ 11*(a+b))
    (caps : NewCaps (2^n) h b (2*w-(n:ℝ)*b))
    (one : 3/2*b-(2*w-(n:ℝ)*b) ≤ 3/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+709/200*b ≤ 2*(w+b) := by
  have gate {x : ℝ} (q : x*b ≤ a) : x*h ≤ 2^n := by
    apply le_of_mul_le_mul_right _ p
    linarith only [cross,mul_le_mul_of_nonneg_right q v]
  rcases le_or_gt a ((12/5)*b) with q0|u1
  · exact entry cell0 e p low high q0
      one (by norm_num)
  rcases le_or_gt a ((17/5)*b) with q1|u2
  · exact entry cell1 e p low high q1
      one (by norm_num)
  rcases le_or_gt a ((19/5)*b) with q2|u3
  · exact entry cell2 e p low high q2
      one (by norm_num)
  rcases le_or_gt a (4*b) with q3|u4
  · exact entry cell3 e p low high q3
      (caps.j06_00 (by linarith only [gate u3.le,v])) (by norm_num)
  rcases le_or_gt a ((41/10)*b) with q4|u5
  · exact entry cell4 e p low high q4
      (caps.j06_01 (by linarith only [gate u4.le,v])) (by norm_num)
  rcases le_or_gt a ((17/4)*b) with q5|u6
  · exact entry cell5 e p low high q5
      (caps.j06_02 (by linarith only [gate u5.le,v])) (by norm_num)
  rcases le_or_gt a ((9/2)*b) with q6|u7
  · exact entry cell6 e p low high q6
      (caps.j06_03 (by linarith only [gate u6.le,v])) (by norm_num)
  rcases le_or_gt a (5*b) with q7|u8
  · exact entry cell7 e p low high q7
      (caps.j06_04 (by linarith only [gate u7.le,v])) (by norm_num)
  rcases le_or_gt a (6*b) with q8|u9
  · exact entry cell8 e p low high q8
      (caps.j06_05 (by linarith only [gate u8.le,v])) (by norm_num)
  rcases le_or_gt a (7*b) with q9|u10
  · exact entry cell9 e p low high q9
      (caps.j06_06 (by linarith only [gate u9.le,v])) (by norm_num)
  rcases le_or_gt a (8*b) with q10|u11
  · exact entry cell10 e p low high q10
      (caps.j06_07 (by linarith only [gate u10.le,v])) (by norm_num)
  rcases le_or_gt a ((17/2)*b) with q11|u12
  · exact entry cell11 e p low high q11
      (caps.j06_08 (by linarith only [gate u11.le,v])) (by norm_num)
  rcases le_or_gt a ((37/4)*b) with q12|u13
  · exact entry cell12 e p low high q12
      (caps.j06_09 (by linarith only [gate u12.le,v])) (by norm_num)
  rcases le_or_gt a (10*b) with q13|u14
  · exact entry cell13 e p low high q13
      (caps.j06_10 (by linarith only [gate u13.le,v])) (by norm_num)
  exact entry cell14 e p low high bound
    (caps.j06_11 (by linarith only [gate u14.le,v])) (by norm_num)

theorem on_tail (f : SignedGap.Inputs α) : Rate α (39/5) (709/200) 0 := by
  intro V A B a p j v c w
  rw [zero_mul,sub_zero]
  have t : (709/200:ℝ) ≤ 4 := by norm_num
  have clear (y : ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+4*#B ≤ 2*(AverageGap.mass B+#B)) :
      ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+709/200*#B ≤ 2*(AverageGap.mass B+#B) := by
    linarith only [y,mul_le_mul_of_nonneg_right t (show 0 ≤ (#B:ℝ) by positivity)]
  rcases le_total (16*((#A:ℝ)+#B)) (2*2^#V) with m|m
  · have e := f.rates.far a p j v c m
    rw [zero_mul,sub_zero] at e
    exact clear e
  by_cases e : #B=0
  · simp only [card_eq_zero.mp e,card_empty,Nat.cast_zero,add_zero,sub_self,mul_zero,
      AverageGap.mass,sum_empty,le_refl]
  have g := Nat.pos_of_ne_zero e
  rcases le_total (11*#(cone V B)) (2^#V) with y|y
  · exact clear (low_rate a p j g y)
  have q := compare_sizes p a j y
  norm_num at q
  apply passage (n:=#V) (h:=#(cone V B)) (by positivity) (by exact_mod_cast g)
    (by positivity) (by exact_mod_cast UnionImage.stable j a p) q (by linarith only [w])
    (by linarith only [m,show 0 ≤ (#A:ℝ) by positivity,show 0 ≤ (#B:ℝ) by positivity])
    (f.bounds V A B a p j v c) (f.earlier.plain V A B a p j v c).base

end Frankl.SmallBlocks
