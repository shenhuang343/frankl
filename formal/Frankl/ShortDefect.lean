module

public import Frankl.DenseDefect

/-!
# Initial counts with room for a uniform error estimate
-/

@[expose] public section
namespace Frankl.MeanStability
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m w k : ℕ}
lemma majorant (p : m^100 ≤ 2^k) (q : (2*k+709)*m ≤ 400*w) :
    Above m w := by
  have t := power_upper m 1 k 100 (x:=(m:ℝ)) (by simp)
  by_cases h : m=0
  · subst m
    unfold Above
    simp
  have v := t (by omega) (by decide) (by decide) (by simpa using p)
  have e : (2*(k:ℝ)+709)*m ≤ 400*w := by exact_mod_cast q
  push_cast at v
  unfold Above
  linarith only [e,mul_le_mul_of_nonneg_left v (show 0 ≤ (m:ℝ) by positivity)]

lemma initial_counts (p : 10 ≤ m) (u : m ≤ 19) (a : 9*m ≤ 2*w+22) (b : 4*m ≤ w+5) :
    Above m w := by
  rcases (show m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact majorant (k:=333) (by decide +kernel) (by omega)
  · exact majorant (k:=346) (by decide +kernel) (by omega)
  · exact majorant (k:=359) (by decide +kernel) (by omega)
  · exact majorant (k:=371) (by decide +kernel) (by omega)
  · exact majorant (k:=381) (by decide +kernel) (by omega)
  · exact majorant (k:=391) (by decide +kernel) (by omega)
  · exact majorant (k:=400) (by decide +kernel) (by omega)
  · exact majorant (k:=409) (by decide +kernel) (by omega)
  · exact majorant (k:=417) (by decide +kernel) (by omega)
  · exact majorant (k:=425) (by decide +kernel) (by omega)

theorem first_case (s : Data α) (cl : Joined P) (r : Reduces P) (p : P ⊆ V.powerset)
    (m : 10 ≤ #P) (h : #V=6 ∨ #P ≤ 12) : Concentrated P V := by
  apply trivial_case m
  rw [← CountAll.whole_weight]
  have b := next_integer cl r m
  rcases h with f|f
  · have d := discrete cl r V
    rw [inter_eq_left.mpr p,f] at d
    exact initial_counts m d.count (numerator s.dense cl r p f) b
  exact initial_counts m (by omega) (by omega) b

variable {b w' : ℝ}

lemma lower_few (cl : Joined A) (r : Reduces A)
    (short : #A ≤ 9) (large : 13 ≤ (#A:ℝ)+b)
    (inc : ((#A:ℝ)+b)*lg (#A+b)-#A*lg #A+387/100*b-37/500*#A ≤ 2*(w'+b)) :
    Above (#A+b) (AverageGap.mass A+w'+b) := by
  unfold Above
  have n : 0 ≤ (#A:ℝ) := by positivity
  rcases le_or_gt #A 4 with t|t
  · have k : (#A:ℝ) ≤ 4 := by exact_mod_cast t
    linarith only [n,k,large,inc,CountAll.short cl r t]
  have l : 5 ≤ (#A:ℝ) := by exact_mod_cast (show 5 ≤ #A from t)
  have h : (#A:ℝ) ≤ 9 := by exact_mod_cast short
  have v := chord_bound (x:=5) (y:=9) (by norm_num) (by norm_num)
    (s:=9-#A) (t:=#A-5) (by linarith only [h]) (by linarith only [l]) (by linarith)
    (m:=#A) (by ring)
  have i := mul_le_mul_of_nonneg_left five_bounds.2 (sub_nonneg.mpr h)
  have j := mul_le_mul_of_nonneg_left cost_nine (sub_nonneg.mpr l)
  linarith only [l,h,large,inc,v,i,j,short_cost cl r short]

end Frankl.MeanStability
