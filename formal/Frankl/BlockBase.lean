module

public import Frankl.BlockTail

/-!
# The short lower face and the initial counts
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n : ℕ} {a b w : ℝ}

lemma few_at_first (e : 0 ≤ a) (p : 0 < b) (q : a ≤ 9/4*b)
    (low : 39/10*(a+b) ≤ 2^n) (high : 2^n ≤ 4*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 3/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+387/100*b ≤ 2*(w+b) := by
  have k : lg (1+1/(9/4)) ≤ 8/15 :=
    power_upper 13 9 8 15 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have t := log_dyadic 2
  norm_num at t
  exact added e p (by norm_num) (by norm_num) q k score (by norm_num) (by norm_num)
    low high log39 t.ge (by norm_num) (by norm_num)

lemma split_few (f : SignedGap.Inputs α) (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (j : Stable A B) (s : 3*#(cone V B) ≤ 2^#V) (c : Controls V A B)
    (small : #A ≤ 9) (hi : 13 ≤ #A+#B) (w : 39/5*((#A:ℝ)+#B) ≤ 2*2^#V) :
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+387/100*#B-37/500*#A ≤
      2*(AverageGap.mass B+#B) := by
  rcases le_total (8*((#A:ℝ)+#B)) (2*2^#V) with u|u
  · exact f.rates.case0 a p j s c u
  have h : 13 ≤ (#A:ℝ)+#B := by exact_mod_cast hi
  have l : (#A:ℝ) ≤ 9 := by exact_mod_cast small
  have n : 0 ≤ (#A:ℝ) := by positivity
  have g := few_at_first (n:=#V) (b:=#B) n (by linarith only [l,h]) (by linarith only [l,h])
    (by linarith only [w]) (by linarith only [u]) (f.earlier.plain V A B a p j s c).base
  linarith only [n,g]

lemma after_nine (cl : Joined A) (r : Reduces A)
    (short : #A ≤ 9) (large : 13 ≤ (#A:ℝ)+b)
    (inc : ((#A:ℝ)+b)*lg (#A+b)-#A*lg #A+387/100*b-37/500*#A ≤ 2*(w+b)) :
    ((#A:ℝ)+b)*lg (#A+b)+DenseLimit.target*(#A+b) < 2*(AverageGap.mass A+w+b) := by
  have n : 0 ≤ (#A:ℝ) := by positivity
  have g := mul_le_mul_of_nonneg_right target_upper.le
    (show 0 ≤ (#A:ℝ)+b by linarith only [large])
  rcases le_or_gt #A 4 with t|t
  · have k : (#A:ℝ) ≤ 4 := by exact_mod_cast t
    linarith only [n,k,g,large,inc,CountAll.short cl r t]
  have l : 5 ≤ (#A:ℝ) := by exact_mod_cast (show 5 ≤ #A from t)
  have h : (#A:ℝ) ≤ 9 := by exact_mod_cast short
  have v := chord_bound (x:=5) (y:=9) (by norm_num) (by norm_num)
    (s:=9-#A) (t:=#A-5) (by linarith only [h]) (by linarith only [l]) (by linarith)
    (m:=#A) (by ring)
  have i := mul_le_mul_of_nonneg_left five_bounds.2 (sub_nonneg.mpr h)
  have j := mul_le_mul_of_nonneg_left cost_nine (sub_nonneg.mpr l)
  linarith only [g,l,h,large,inc,v,i,j,short_cost cl r short]

lemma first_counts (cl : Joined P) (r : Reduces P) (m : 10 ≤ #P) (u : #P ≤ 12) :
    (#P:ℝ)*lg #P+DenseLimit.target*#P < 2*AverageGap.mass P := by
  rw [← CountAll.whole_weight]
  have b := next_integer cl r m
  exact DenseLimit.initial m (by omega) (by omega) b


end Frankl.SmallBlocks
