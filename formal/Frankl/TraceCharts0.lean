module

public import Frankl.TraceSlabs2

/-!
# Affine bounds for the trace term, part 1
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

lemma chart0 : Flat (1/4) (7/20) (232939/50000) (90001/20000) (-4809/6250) (-589127/100000) := by
  exact build_flat (i:=(7/4)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 7 4 88 109 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart1 : Flat (1/4) (7/20) (393743/100000) (244269/50000) (-1603/2500) (-615431/100000) := by
  exact build_flat (i:=2) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart2 : Flat (1/4) (2/5) (456847/100000) (414989/100000) (-4809/6250) (-286221/50000) := by
  exact build_flat (i:=(31/20)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 31 20 98 155 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart3 : Flat (1/4) (2/5) (435207/100000) (214311/50000) (-4809/6250) (-286221/50000) := by
  exact build_flat (i:=(13/8)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart4 : Flat (1/4) (1/2) (331123/100000) (214311/50000) (-4809/6250) (-546421/100000) := by
  exact build_flat (i:=(13/8)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart5 : Flat (1/4) (1/2) (59011/20000) (90001/20000) (-4809/6250) (-546421/100000) := by
  exact build_flat (i:=(7/4)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 7 4 88 109 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart6 : Flat (1/4) (11/20) (311097/100000) (414989/100000) (-1603/2500) (-562309/100000) := by
  exact build_flat (i:=(31/20)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 11 69 80 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 31 20 98 155 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart7 : Flat (1/4) (11/20) (18091/6250) (214311/50000) (-1603/2500) (-140577/25000) := by
  exact build_flat (i:=(13/8)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 11 69 80 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart8 : Flat (3/10) (11/20) (338909/100000) (352921/100000) (-4809/6250) (-125923/25000) := by
  exact build_flat (i:=(5/4)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 3 667 384 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 11 69 80 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 4 47 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart9 : Flat (7/20) (2/5) (102483/25000) (352921/100000) (-4809/6250) (-519051/100000) := by
  exact build_flat (i:=(5/4)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 4 47 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart10 : Flat (7/20) (2/5) (46733/12500) (380421/100000) (-4809/6250) (-519051/100000) := by
  exact build_flat (i:=(11/8)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 8 283 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart11 : Flat (7/20) (2/5) (337797/100000) (405529/100000) (-40497/50000) (-511651/100000) := by
  exact build_flat (i:=(3/2)) (d:=(57/32))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 2 210 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 57 32 314 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart12 : Flat (7/20) (2/5) (337797/100000) (405529/100000) (-75683/100000) (-521437/100000) := by
  exact build_flat (i:=(3/2)) (d:=(61/32))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 2 210 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 61 32 336 361 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart13 : Flat (7/20) (2/5) (32337/10000) (414989/100000) (-4809/6250) (-519051/100000) := by
  exact build_flat (i:=(31/20)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 31 20 98 155 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart14 : Flat (7/20) (1/2) (217241/100000) (214311/50000) (-4809/6250) (-12237/2500) := by
  exact build_flat (i:=(13/8)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Frankl.WeightedGap
