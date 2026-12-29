module

public import Frankl.RateGrid

/-!
# All twelve increments from the fifty local estimates
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {l L r z u : ℝ}

theorem scaled (f : Inputs α) (v : Scale l r z u) (d : L = 2*l) :
    Rate α L r z := by
  subst L
  intro V A B a p j s c w
  obtain ⟨_,_,t,k⟩ := v.valid
  have base : 0 ≤ z*(#A:ℝ) := by positivity
  by_cases e : #B=0
  · simp only [card_eq_zero.mp e,card_empty,Nat.cast_zero,add_zero,sub_self,mul_zero,
      AverageGap.mass,sum_empty,mul_zero,zero_sub,neg_nonpos]
    exact base
  have g := Nat.pos_of_ne_zero e
  have b : 0 < (#B:ℝ) := by exact_mod_cast g
  have clear (y : ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+4*#B ≤ 2*(AverageGap.mass B+#B)) :
      ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+r*#B-z*#A ≤ 2*(AverageGap.mass B+#B) := by
    linarith only [y,base,mul_le_mul_of_nonneg_right t b.le]
  rcases le_total (11*#(cone V B)) (2^#V) with y|y
  · exact clear (low_rate a p j g y)
  have q := compare_sizes p a j y
  norm_num at q
  have fin (hi : 2^#V ≤ 64*((#A:ℝ)+#B))
      (h : 2^#V ≤ 32*((#A:ℝ)+#B) ∨ (#A:ℝ) ≤ 6*#B) :
      ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+r*#B-z*#A ≤ 2*(AverageGap.mass B+#B) :=
    grid (n:=#V) (h:=#(cone V B)) v (by exact_mod_cast s) (by positivity) b
      (by positivity) (by exact_mod_cast UnionImage.stable j a p) q (by linarith only [w])
      hi h (f.bounds V A B a p j s c) (f.earlier.plain V A B a p j s c).base
      (f.earlier.extra V A B a p j s c).q1
  rcases le_total (2^#V) (32*((#A:ℝ)+#B)) with h|h
  · exact fin (by linarith only [h,show 0 ≤ (#A:ℝ) by positivity,b]) (Or.inl h)
  rcases le_total (6*#(cone V B)) (2^#V) with o|o
  · exact clear (central_rate a p j c g o y h)
  rcases le_total (2^#V) (64*((#A:ℝ)+#B)) with l|l
  · have m := compare_sizes p a j o
    norm_num at m
    exact fin l (Or.inr m)
  exact clear (high_rate a p j c g s o l)

theorem Inputs.rates (f : Inputs α) : Rates α where
  upper := scaled f .r0 (by norm_num)
  far := scaled f .r1 (by norm_num)
  case0 := scaled f .r2 (by norm_num)
  case1 := scaled f .r3 (by norm_num)
  case2 := scaled f .r4 (by norm_num)
  case3 := scaled f .r5 (by norm_num)
  case4 := scaled f .r6 (by norm_num)
  case5 := scaled f .r7 (by norm_num)
  case6 := scaled f .r8 (by norm_num)
  case7 := scaled f .r9 (by norm_num)
  case8 := scaled f .r10 (by norm_num)
  case9 := scaled f .r11 (by norm_num)

end Frankl.SignedGap
