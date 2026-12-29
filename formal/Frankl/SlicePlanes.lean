module

public import Frankl.SliceChords

/-!
# Thirty rational estimates for two changes
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma plane0 : Plane 6 (15/2) (37927/100000) (507/2500) (-1107/10000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 476 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 15 4 471 247 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane1 : Plane 6 8 (37927/100000) (801/5000) (-9651/100000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 476 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane2 : Plane 6 9 (37927/100000) (17/200) (-7143/100000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 476 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 2 447 206 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane3 : Plane 6 9 (6423/10000) (17/200) (-747/6250) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 2 447 206 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane4 : Plane 6 10 (6423/10000) (41/2000) (-9803/100000) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 3 1 569 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane5 : Plane (15/2) (17/2) (37927/100000) (-263/5000) (-213/5000) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 476 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 15 4 471 247 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane6 : Plane 8 (17/2) (37927/100000) (-1007/10000) (-391/12500) := by
  exact build_plane (e:=5) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 5 1 476 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane7 : Plane 8 (21/2) (86469/100000) (-1223/5000) (-3887/50000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 685 244 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane8 : Plane 8 (25/2) (105731/100000) (-1777/5000) (-7581/100000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 193 73 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane9 : Plane 8 (27/2) (4909/4000) (-201/500) (-8419/100000) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 708 257 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane10 : Plane 8 (29/2) (137927/100000) (-111/250) (-2243/25000) := by
  exact build_plane (e:=10) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 1 681 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 29 4 986 345 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane11 : Plane (17/2) 9 (6423/10000) (-1857/10000) (-5937/100000) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 17 4 549 263 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 2 447 206 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane12 : Plane 9 20 (6423/10000) (-7273/10000) (6099/100000) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 9 2 447 206 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 10 1 485 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane13 : Plane 10 20 (6423/10000) (-8219/10000) (1409/20000) := by
  exact build_plane (e:=6) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 6 1 654 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 10 1 485 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane14 : Plane 10 20 (86469/100000) (-8219/10000) (361/10000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 685 244 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 10 1 485 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane15 : Plane (21/2) 11 (86469/100000) (-4831/10000) (-3231/100000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 685 244 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 2 1333 542 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane16 : Plane (21/2) 24 (4909/4000) (-4823/5000) (1361/100000) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 12 1 1287 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane17 : Plane 11 (23/2) (86469/100000) (-137/250) (-2051/100000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 685 244 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 11 2 1333 542 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 23 4 482 191 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane18 : Plane (23/2) 12 (86469/100000) (-3057/5000) (-949/100000) := by
  exact build_plane (e:=7) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 7 1 685 244 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 23 4 482 191 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane19 : Plane 12 (25/2) (105731/100000) (-6719/10000) (-2517/100000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 193 73 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane20 : Plane 12 24 (105731/100000) (-10849/10000) (4367/100000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 12 1 1287 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane21 : Plane (25/2) (29/2) (105731/100000) (-4027/5000) (-381/100000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 193 73 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 29 4 986 345 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane22 : Plane (25/2) (29/2) (4909/4000) (-4027/5000) (-149/6250) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 193 73 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 29 4 986 345 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane23 : Plane (25/2) 24 (105731/100000) (-1401/1250) (2333/50000) := by
  exact build_plane (e:=8) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 193 73 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 12 1 1287 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane24 : Plane (25/2) 24 (4909/4000) (-1401/1250) (2663/100000) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 25 4 193 73 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 12 1 1287 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane25 : Plane (27/2) 15 (4909/4000) (-4433/5000) (-31/2500) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 708 257 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 15 2 718 247 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane26 : Plane (27/2) 24 (4909/4000) (-19/16) (1609/50000) := by
  exact build_plane (e:=9) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 9 1 485 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 27 4 708 257 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 12 1 1287 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane27 : Plane (29/2) 16 (137927/100000) (-197/200) (-151/10000) := by
  exact build_plane (e:=10) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 1 681 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 29 4 986 345 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane28 : Plane (29/2) 24 (137927/100000) (-12483/10000) (1061/50000) := by
  exact build_plane (e:=10) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 1 681 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 29 4 986 345 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 12 1 1287 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

lemma plane29 : Plane 15 24 (137927/100000) (-12767/10000) (2359/100000) := by
  exact build_plane (e:=10) (by norm_num) (by norm_num) (by norm_num)
    (power_upper 10 1 681 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (power_lower 15 2 718 247 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (power_lower 12 1 1287 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num)

end Frankl.AdjacentGap
