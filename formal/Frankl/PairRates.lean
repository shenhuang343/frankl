module

public import Frankl.PairWindows

/-!
# Thirteen further increments from the same local estimates
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

inductive Threshold : ℝ → ℝ → ℝ → Prop where
  | p0 : Threshold (15/4) (17553/5000) (471/247)
  | p1 : Threshold 4 (17847/5000) 2
  | p2 : Threshold (17/4) (1449/400) (549/263)
  | p3 : Threshold (9/2) (18353/5000) (447/206)
  | p4 : Threshold 5 (2346/625) (339/146)
  | p5 : Threshold (21/4) (18947/5000) (311/130)
  | p6 : Threshold (11/2) (19109/5000) (1333/542)
  | p7 : Threshold (23/4) (38511/10000) (482/191)
  | p8 : Threshold 6 (19387/5000) (928/359)
  | p9 : Threshold (25/4) (39011/10000) (193/73)
  | p10 : Threshold (27/4) (4927/1250) (708/257)
  | p11 : Threshold (29/4) (19867/5000) (986/345)
  | p12 : Threshold (15/2) (19933/5000) (718/247)

variable {l r u x y t k j D E F h w a b : ℝ} {n : ℕ}

lemma Threshold.bounds (z : Threshold l r u) : 0 < l ∧ l < 11 ∧ r ≤ 4 ∧ u ≤ lg l := by
  cases z with
  | p0 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 15 4 471 247 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p1 => exact ⟨by norm_num,by norm_num,by norm_num,by simpa using (power_lower (x:=4) 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p2 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p3 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 9 2 447 206 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p4 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p5 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p6 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 11 2 1333 542 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p7 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 23 4 482 191 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p8 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p9 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 25 4 193 73 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p10 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 27 4 708 257 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p11 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 29 4 986 345 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩
  | p12 => exact ⟨by norm_num,by norm_num,by norm_num,(power_lower 15 2 718 247 (by norm_num) (by decide) (by decide) (by decide +kernel))⟩

lemma band (c : Cell x y t k j D E F) (z : Threshold l r u)
    (e : 0 ≤ a) (p : 0 < b) (low : l*(a+b) ≤ 2^n) (high : 2^n ≤ 11*(a+b))
    (q : a ≤ y*b) (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ D*2^n)
    (check : D*(y+1)*l ≤ u+(2+3/2-r-y*k)) :
    (a+b)*lg (a+b)-a*lg a+r*b ≤ 2*(w+b) := by
  obtain ⟨left,right,cap,v⟩ := z.bounds
  exact added e p c.right c.dpos q c.fee score left right low high v at11 check
    (by linarith only [cap,c.second])

lemma point0 (z : Threshold l r u) :
    (3/100)*((12/5)+1)*l ≤ u+(2+3/2-r-(12/5)*(100/199)) := by
  cases z <;> norm_num

lemma point1 (z : Threshold l r u) :
    (3/100)*((17/5)+1)*l ≤ u+(2+3/2-r-(17/5)*(77/207)) := by
  cases z <;> norm_num

lemma point2 (z : Threshold l r u) :
    (3/100)*((19/5)+1)*l ≤ u+(2+3/2-r-(19/5)*(91/270)) := by
  cases z <;> norm_num

lemma point3 (z : Threshold l r u) :
    (37/1250)*(4+1)*l ≤ u+(2+3/2-r-4*(66/205)) := by
  cases z <;> norm_num

lemma point4 (z : Threshold l r u) :
    (147/5000)*((41/10)+1)*l ≤ u+(2+3/2-r-(41/10)*(74/235)) := by
  cases z <;> norm_num

lemma point5 (z : Threshold l r u) :
    (283/10000)*((17/4)+1)*l ≤ u+(2+3/2-r-(17/4)*(25/82)) := by
  cases z <;> norm_num

lemma point6 (z : Threshold l r u) :
    (537/20000)*((9/2)+1)*l ≤ u+(2+3/2-r-(9/2)*(141/487)) := by
  cases z <;> norm_num

lemma point7 (z : Threshold l r u) :
    (609/25000)*(5+1)*l ≤ u+(2+3/2-r-5*(116/441)) := by
  cases z <;> norm_num

lemma point8 (z : Threshold l r u) :
    (413/20000)*(6+1)*l ≤ u+(2+3/2-r-6*(127/571)) := by
  cases z <;> norm_num

lemma point9 (z : Threshold l r u) :
    (893/50000)*(7+1)*l ≤ u+(2+3/2-r-7*(21/109)) := by
  cases z <;> norm_num

lemma point10 (z : Threshold l r u) :
    (157/10000)*(8+1)*l ≤ u+(2+3/2-r-8*(26/153)) := by
  cases z <;> norm_num

lemma point11 (z : Threshold l r u) :
    (37/2500)*((17/2)+1)*l ≤ u+(2+3/2-r-(17/2)*(69/430)) := by
  cases z <;> norm_num

lemma point12 (z : Threshold l r u) :
    (17/1250)*((37/4)+1)*l ≤ u+(2+3/2-r-(37/4)*(113/763)) := by
  cases z <;> norm_num

lemma point13 (z : Threshold l r u) :
    (63/5000)*(10+1)*l ≤ u+(2+3/2-r-10*(70/509)) := by
  cases z <;> norm_num

lemma point14 (z : Threshold l r u) :
    (229/20000)*(11+1)*l ≤ u+(2+3/2-r-11*(29/231)) := by
  cases z <;> norm_num

set_option maxHeartbeats 600000 in
theorem bands (z : Threshold l r u) (v : 0 ≤ h)
    (p : 0 < b) (e : 0 ≤ a) (cross : a*h ≤ b*2^n)
    (bound : a ≤ 11*b) (low : l*(a+b) ≤ 2^n)
    (high : 2^n ≤ 11*(a+b))
    (caps : NewCaps (2^n) h b (2*w-(n:ℝ)*b))
    (one : 3/2*b-(2*w-(n:ℝ)*b) ≤ 3/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+r*b ≤ 2*(w+b) := by
  have gate {x : ℝ} (q : x*b ≤ a) : x*h ≤ 2^n := by
    apply le_of_mul_le_mul_right _ p
    linarith only [cross,mul_le_mul_of_nonneg_right q v]
  rcases le_or_gt a ((12/5)*b) with q0|u1
  · exact band cell0 z e p low high q0
      one (point0 z)
  rcases le_or_gt a ((17/5)*b) with q1|u2
  · exact band cell1 z e p low high q1
      one (point1 z)
  rcases le_or_gt a ((19/5)*b) with q2|u3
  · exact band cell2 z e p low high q2
      one (point2 z)
  rcases le_or_gt a (4*b) with q3|u4
  · exact band cell3 z e p low high q3
      (caps.j06_00 (by linarith only [gate u3.le,v])) (point3 z)
  rcases le_or_gt a ((41/10)*b) with q4|u5
  · exact band cell4 z e p low high q4
      (caps.j06_01 (by linarith only [gate u4.le,v])) (point4 z)
  rcases le_or_gt a ((17/4)*b) with q5|u6
  · exact band cell5 z e p low high q5
      (caps.j06_02 (by linarith only [gate u5.le,v])) (point5 z)
  rcases le_or_gt a ((9/2)*b) with q6|u7
  · exact band cell6 z e p low high q6
      (caps.j06_03 (by linarith only [gate u6.le,v])) (point6 z)
  rcases le_or_gt a (5*b) with q7|u8
  · exact band cell7 z e p low high q7
      (caps.j06_04 (by linarith only [gate u7.le,v])) (point7 z)
  rcases le_or_gt a (6*b) with q8|u9
  · exact band cell8 z e p low high q8
      (caps.j06_05 (by linarith only [gate u8.le,v])) (point8 z)
  rcases le_or_gt a (7*b) with q9|u10
  · exact band cell9 z e p low high q9
      (caps.j06_06 (by linarith only [gate u9.le,v])) (point9 z)
  rcases le_or_gt a (8*b) with q10|u11
  · exact band cell10 z e p low high q10
      (caps.j06_07 (by linarith only [gate u10.le,v])) (point10 z)
  rcases le_or_gt a ((17/2)*b) with q11|u12
  · exact band cell11 z e p low high q11
      (caps.j06_08 (by linarith only [gate u11.le,v])) (point11 z)
  rcases le_or_gt a ((37/4)*b) with q12|u13
  · exact band cell12 z e p low high q12
      (caps.j06_09 (by linarith only [gate u12.le,v])) (point12 z)
  rcases le_or_gt a (10*b) with q13|u14
  · exact band cell13 z e p low high q13
      (caps.j06_10 (by linarith only [gate u13.le,v])) (point13 z)
  exact band cell14 z e p low high bound
    (caps.j06_11 (by linarith only [gate u14.le,v])) (point14 z)

theorem increment (f : Inputs α) (s : Threshold l r u) : Rate α (2*l) r 0 := by
  intro V A B a p j v c w
  rw [zero_mul,sub_zero]
  have t := s.bounds.2.2.1
  have clear (y : ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+4*#B ≤ 2*(AverageGap.mass B+#B)) :
      ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+r*#B ≤ 2*(AverageGap.mass B+#B) := by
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
  apply bands (n:=#V) (h:=#(cone V B)) s (by positivity) (by exact_mod_cast g)
    (by positivity) (by exact_mod_cast UnionImage.stable j a p) q (by linarith only [w])
    (by linarith only [m,show 0 ≤ (#A:ℝ) by positivity,show 0 ≤ (#B:ℝ) by positivity])
    (f.bounds V A B a p j v c) (f.earlier.plain V A B a p j v c).base

end Frankl.AdjacentGap
