module

public import Frankl.TraceCharts1

/-!
# Affine bounds for the trace term, part 3
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

lemma chart30 : Flat (2/5) (3/5) (23527/12500) (380421/100000) (-44391/100000) (-262073/50000) := by
  exact build_flat (i:=(11/8)) (d:=(13/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 3 283 384 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 8 283 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 13 4 386 227 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart31 : Flat (2/5) (3/5) (152149/100000) (405529/100000) (-44391/100000) (-524147/100000) := by
  exact build_flat (i:=(3/2)) (d:=(13/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 3 283 384 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 2 210 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 13 4 386 227 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart32 : Flat (2/5) (3/5) (7879/100000) (244269/50000) (-44391/100000) (-524147/100000) := by
  exact build_flat (i:=2) (d:=(13/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 3 283 384 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 13 4 386 227 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart33 : Flat (9/20) (11/20) (22787/12500) (380421/100000) (-1603/2500) (-28981/6250) := by
  exact build_flat (i:=(11/8)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 9 485 421 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 11 69 80 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 8 283 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart34 : Flat (9/20) (11/20) (146229/100000) (405529/100000) (-1603/2500) (-28981/6250) := by
  exact build_flat (i:=(3/2)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 9 485 421 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 11 69 80 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 2 210 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart35 : Flat (9/20) 1 (11087/50000) (380421/100000) (-1603/2500) (-391641/100000) := by
  exact build_flat (i:=(11/8)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 9 485 421 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 8 283 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart36 : Flat (1/2) 1 (-47237/100000) (414989/100000) (-4809/6250) (-346421/100000) := by
  exact build_flat (i:=(31/20)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 31 20 98 155 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart37 : Flat (1/2) 1 (-47237/100000) (414989/100000) (-26231/50000) (-16067/4000) := by
  exact build_flat (i:=(31/20)) (d:=(11/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 31 20 98 155 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 11 4 1439 986 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart38 : Flat (1/2) 1 (-68877/100000) (214311/50000) (-26231/50000) (-16067/4000) := by
  exact build_flat (i:=(13/8)) (d:=(11/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 11 4 1439 986 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart39 : Flat (11/20) (13/20) (24267/20000) (352921/100000) (-4809/6250) (-384027/100000) := by
  exact build_flat (i:=(5/4)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 11 69 80 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 13 133 214 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 4 47 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart40 : Flat (11/20) 1 (-10693/12500) (214311/50000) (-1603/2500) (-178029/50000) := by
  exact build_flat (i:=(13/8)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 11 69 80 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart41 : Flat (3/5) 1 (-100387/100000) (214311/50000) (-44391/100000) (-197133/50000) := by
  exact build_flat (i:=(13/8)) (d:=(13/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 3 283 384 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 13 4 386 227 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart42 : Flat (13/20) 1 (66601/100000) (144269/50000) (-4809/6250) (-150781/50000) := by
  exact build_flat (i:=1) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 13 133 214 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Frankl.WeightedGap
