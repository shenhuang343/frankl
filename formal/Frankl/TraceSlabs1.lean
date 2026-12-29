module

public import Frankl.TraceSlabs0

/-!
# Rational estimates for two adjacent deficits, part 2
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

lemma slab18 : Plane (13/2) (17/2) (6423/10000) (5743/100000) (-5829/50000) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 13 4 403 237 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab19 : Plane 7 8 (105731/100000) (4129/100000) (-8749/50000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 7 2 197 109 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab20 : Plane 7 (17/2) (105731/100000) (-7/50000) (-8157/50000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 7 2 197 109 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab21 : Plane 7 9 (205731/100000) (-479/12500) (-303/1250) := by
  exact build_plane (e:=16) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 16 1 4 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 7 2 197 109 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 2 779 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab22 : Plane (15/2) 8 (1517/4000) (-253/25000) (-5393/100000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 15 4 471 247 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab23 : Plane (15/2) 11 (1517/4000) (-1393/6250) (281/100000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 15 4 471 247 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 2 1515 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab24 : Plane 8 (17/2) (1517/4000) (-2519/25000) (-1563/50000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab25 : Plane 8 (21/2) (6423/10000) (-24461/100000) (-4339/100000) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab26 : Plane 8 (21/2) (21617/25000) (-24461/100000) (-3887/50000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 991 353 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab27 : Plane 8 (21/2) (4909/4000) (-24461/100000) (-6177/50000) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab28 : Plane 8 11 (105731/100000) (-27489/100000) (-9593/100000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 2 1515 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab29 : Plane 8 12 (105731/100000) (-2063/6250) (-4107/50000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab30 : Plane 8 12 (4909/4000) (-2063/6250) (-10217/100000) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab31 : Plane 8 16 (1517/4000) (-1/2) (3427/50000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab32 : Plane (17/2) 9 (21617/25000) (-4639/25000) (-3/32) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 991 353 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 2 779 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab33 : Plane (17/2) 16 (1517/4000) (-55323/100000) (47/625) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 815 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab34 : Plane (17/2) 16 (6423/10000) (-55323/100000) (2711/100000) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab35 : Plane 9 10 (6423/10000) (-3019/10000) (-671/20000) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 2 779 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

end Frankl.WeightedGap
