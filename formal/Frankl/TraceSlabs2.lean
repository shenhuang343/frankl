module

public import Frankl.TraceSlabs1

/-!
# Rational estimates for two adjacent deficits, part 3
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

lemma slab36 : Plane 10 11 (5517/4000) (-22347/50000) (-1259/12500) := by
  exact build_plane (e:=10) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 1 1166 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 2 1515 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab37 : Plane 10 11 (16423/10000) (-22347/50000) (-12477/100000) := by
  exact build_plane (e:=12) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 12 1 907 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 2 1515 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab38 : Plane 10 (23/2) (21617/25000) (-47763/100000) (-131/4000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 991 353 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 23 4 482 191 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab39 : Plane 10 (23/2) (105731/100000) (-47763/100000) (-5851/100000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 23 4 482 191 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab40 : Plane 10 12 (105731/100000) (-50671/100000) (-527/10000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab41 : Plane (21/2) 11 (21617/25000) (-3019/6250) (-3233/100000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 991 353 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 2 1515 616 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab42 : Plane (21/2) (25/2) (21617/25000) (-3573/6250) (-193/12500) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 991 353 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 1893 716 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab43 : Plane (21/2) (25/2) (105731/100000) (-3573/6250) (-4121/100000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 1893 716 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab44 : Plane (23/2) 12 (21617/25000) (-3057/5000) (-949/100000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 991 353 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 23 4 482 191 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab45 : Plane (23/2) (25/2) (105731/100000) (-64017/100000) (-121/4000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 23 4 482 191 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 1893 716 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab46 : Plane (23/2) (27/2) (5517/4000) (-1387/2000) (-713/12500) := by
  exact build_plane (e:=10) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 1 1166 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 23 4 482 191 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 989 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab47 : Plane 12 (27/2) (105731/100000) (-36281/50000) (-1621/100000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 989 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab48 : Plane 12 (27/2) (4909/4000) (-36281/50000) (-29/800) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 989 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab49 : Plane (25/2) (27/2) (105731/100000) (-7561/10000) (-117/10000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 1893 716 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 989 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab50 : Plane (25/2) (27/2) (4909/4000) (-7561/10000) (-1587/50000) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 1893 716 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 989 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab51 : Plane (27/2) (29/2) (5517/4000) (-86307/100000) (-399/12500) := by
  exact build_plane (e:=10) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 1 1166 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 989 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 29 4 986 345 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma slab52 : Plane (27/2) 16 (5517/4000) (-93119/100000) (-2183/100000) := by
  exact build_plane (e:=10) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 1 1166 351 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 989 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

end Frankl.WeightedGap
