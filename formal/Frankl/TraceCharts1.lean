module

public import Frankl.TraceCharts0

/-!
# Affine bounds for the trace term, part 2
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

lemma chart15 : Flat (7/20) (1/2) (217241/100000) (214311/50000) (-26231/50000) (-272367/50000) := by
  exact build_flat (i:=(13/8)) (d:=(11/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 11 4 1439 986 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart16 : Flat (7/20) (1/2) (90587/50000) (90001/20000) (-26231/50000) (-272367/50000) := by
  exact build_flat (i:=(7/4)) (d:=(11/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 7 4 88 109 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 11 4 1439 986 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart17 : Flat (7/20) (1/2) (109039/100000) (244269/50000) (-26231/50000) (-272367/50000) := by
  exact build_flat (i:=2) (d:=(11/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 11 4 1439 986 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart18 : Flat (7/20) (11/20) (51213/25000) (414989/100000) (-1603/2500) (-251937/50000) := by
  exact build_flat (i:=(31/20)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 11 69 80 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 31 20 98 155 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart19 : Flat (7/20) (11/20) (45803/25000) (214311/50000) (-1603/2500) (-251937/50000) := by
  exact build_flat (i:=(13/8)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 11 69 80 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart20 : Flat (7/20) (13/20) (38357/12500) (144269/50000) (-4809/6250) (-14304/3125) := by
  exact build_flat (i:=1) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 13 133 214 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart21 : Flat (7/20) (13/20) (270789/100000) (322521/100000) (-4809/6250) (-14304/3125) := by
  exact build_flat (i:=(9/8)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 13 133 214 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 8 61 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart22 : Flat (7/20) (3/4) (19129/12500) (380421/100000) (-26231/50000) (-248507/50000) := by
  exact build_flat (i:=(11/8)) (d:=(11/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 4 3 149 359 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 8 283 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 11 4 1439 986 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart23 : Flat (7/20) (3/4) (29241/25000) (405529/100000) (-26231/50000) (-248507/50000) := by
  exact build_flat (i:=(3/2)) (d:=(11/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 4 3 149 359 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 2 210 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 11 4 1439 986 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart24 : Flat (7/20) 1 (-57/2000) (214311/50000) (-44391/100000) (-491803/100000) := by
  exact build_flat (i:=(13/8)) (d:=(13/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 20 7 571 377 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 1 1 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 13 4 386 227 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart25 : Flat (2/5) (9/20) (52699/25000) (214311/50000) (-1603/2500) (-254491/50000) := by
  exact build_flat (i:=(13/8)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 9 485 421 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart26 : Flat (2/5) (9/20) (174729/100000) (90001/20000) (-1603/2500) (-254491/50000) := by
  exact build_flat (i:=(7/4)) (d:=(9/4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 20 9 485 421 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 7 4 88 109 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart27 : Flat (2/5) (1/2) (42213/20000) (405529/100000) (-4809/6250) (-468359/100000) := by
  exact build_flat (i:=(3/2)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 2 210 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart28 : Flat (2/5) (1/2) (98319/50000) (414989/100000) (-4809/6250) (-468359/100000) := by
  exact build_flat (i:=(31/20)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 31 20 98 155 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma chart29 : Flat (2/5) (1/2) (87499/50000) (214311/50000) (-4809/6250) (-468359/100000) := by
  exact build_flat (i:=(13/8)) (d:=(15/8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 2 464 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_upper 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 8 166 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_upper 15 8 263 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Frankl.WeightedGap
