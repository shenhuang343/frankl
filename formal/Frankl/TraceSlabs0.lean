module

public import Frankl.FaceScale

/-!
# Rational estimates for two adjacent deficits, part 1
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

lemma slab0 : Plane (7/2) (17/2) (105731/100000) (29437/50000) (-3017/10000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 7 4 88 109 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab1 : Plane 4 8 (4909/4000) (1/2) (-3097/10000) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 2 1 1 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab2 : Plane 5 6 (5731/100000) (49329/100000) (-677/5000) := by
  exact build_plane (e:=4) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 2 193 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab3 : Plane 5 6 (21617/25000) (49329/100000) (-14499/50000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 991 353 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 2 193 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab4 : Plane 5 (17/2) (1517/4000) (27171/100000) (-1189/10000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 2 193 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab5 : Plane 5 9 (1517/4000) (23809/100000) (-5273/50000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 2 193 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 2 779 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab6 : Plane 5 9 (21617/25000) (23809/100000) (-1879/10000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 991 353 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 2 193 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 2 779 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab7 : Plane 5 (23/2) (5517/4000) (10243/100000) (-9773/50000) := by
  exact build_plane (e:=10) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 1 1166 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 2 193 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 23 4 482 191 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab8 : Plane 6 (13/2) (1517/4000) (30061/100000) (-14331/100000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 4 403 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab9 : Plane 6 (15/2) (1517/4000) (10137/50000) (-11069/100000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 15 4 471 247 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab10 : Plane 6 (17/2) (16423/10000) (12103/100000) (-25177/100000) := by
  exact build_plane (e:=12) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 12 1 907 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab11 : Plane 6 11 (1517/4000) (-89/2500) (-781/25000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 2 1515 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab12 : Plane 6 11 (21617/25000) (-89/2500) (-1421/12500) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 991 353 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 2 1515 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab13 : Plane 6 16 (105731/100000) (-23593/100000) (-7267/100000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab14 : Plane 6 16 (4909/4000) (-23593/100000) (-927/10000) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab15 : Plane (13/2) 8 (1517/4000) (391/4000) (-8089/100000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 4 403 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab16 : Plane (13/2) 8 (6423/10000) (391/4000) (-6449/50000) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 4 403 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab17 : Plane (13/2) (17/2) (1517/4000) (5743/100000) (-6849/100000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 4 403 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

end Frankl.WeightedGap
