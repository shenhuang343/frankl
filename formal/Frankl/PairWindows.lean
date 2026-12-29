module

public import Frankl.PairLines

/-!
# Eight affine estimates with their arithmetic witnesses
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma line0 : Line 2 (5/2) (3781/10000) (377/5000) (56/125) := by
  have z : Slope (5289/10000) (2833/5000) (56/125) (56/69) (162/419) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      (power_upper 2833 2167 162 419 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)),by norm_num,by norm_num⟩
  refine line_test (by norm_num) (by norm_num) z (by norm_num) (by norm_num)
    (power_upper 9 4 179 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 10000 5289 635 691 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 10000 4711 177 163 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 5000 2833 209 255 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 5000 2167 310 257 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (by norm_num) (by norm_num)

lemma line1 : Line (5/2) 3 (4019/10000) (329/5000) (457/1000) := by
  have z : Slope (354/625) (5993/10000) (457/1000) (457/543) (151/260) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      (power_upper 5993 4007 151 260 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)),by norm_num,by norm_num⟩
  refine line_test (by norm_num) (by norm_num) z (by norm_num) (by norm_num)
    (power_upper 11 4 1439 986 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 625 354 269 328 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 625 271 217 180 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 10000 5993 277 375 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 10000 4007 347 263 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (by norm_num) (by norm_num)

lemma line2 : Line 3 (7/2) (1057/2500) (147/2500) (231/500) := by
  have z : Slope (749/1250) (3143/5000) (231/500) (231/269) (186/245) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      (power_upper 3143 1857 186 245 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)),by norm_num,by norm_num⟩
  refine line_test (by norm_num) (by norm_num) z (by norm_num) (by norm_num)
    (power_upper 13 4 369 217 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 1250 749 283 383 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 1250 501 492 373 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 5000 3143 286 427 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 5000 1857 543 380 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (by norm_num) (by norm_num)

lemma line3 : Line (7/2) 4 (2201/5000) (269/5000) (463/1000) := by
  have z : Slope (1257/2000) (3277/5000) (463/1000) (463/537) (179/193) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      (power_upper 3277 1723 179 193 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)),by norm_num,by norm_num⟩
  refine line_test (by norm_num) (by norm_num) z (by norm_num) (by norm_num)
    (power_upper 15 4 553 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 2000 1257 199 297 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 2000 743 5851 4096 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 5000 3277 153 251 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 5000 1723 561 365 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (by norm_num) (by norm_num)

lemma line4 : Line 4 5 (1159/2500) (241/5000) (111/250) := by
  have z : Slope (1641/2500) (3523/5000) (111/250) (111/139) (227/181) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      (power_upper 3523 1477 227 181 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)),by norm_num,by norm_num⟩
  refine line_test (by norm_num) (by norm_num) z (by norm_num) (by norm_num)
    (power_upper 9 2 332 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 2500 1641 99 163 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 2500 859 131 85 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 5000 3523 197 390 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 5000 1477 1286 731 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (by norm_num) (by norm_num)

lemma line5 : Line 5 6 (611/1250) (431/10000) (203/500) := by
  have z : Slope (7043/10000) (3737/5000) (203/500) (203/297) (385/246) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      (power_upper 3737 1263 385 246 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)),by norm_num,by norm_num⟩
  refine line_test (by norm_num) (by norm_num) z (by norm_num) (by norm_num)
    (power_upper 11 2 2425 986 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 10000 7043 44 87 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 10000 2957 508 289 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 5000 3737 134 319 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 5000 1263 1195 602 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (by norm_num) (by norm_num)

lemma line6 : Line 6 7 (5073/10000) (1/25) (43/125) := by
  have z : Slope (7473/10000) (7873/10000) (43/125) (43/82) (270/143) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      (power_upper 7873 2127 270 143 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)),by norm_num,by norm_num⟩
  refine line_test (by norm_num) (by norm_num) z (by norm_num) (by norm_num)
    (power_upper 13 2 586 217 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 10000 7473 137 326 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 10000 2527 256 129 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 10000 7873 59 171 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 10000 2127 958 429 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (by norm_num) (by norm_num)

lemma line7 : Line 7 8 (5191/10000) (383/10000) (129/500) := by
  have z : Slope (492/625) (1651/2000) (129/500) (129/371) (565/252) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      (power_upper 1651 349 565 252 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)),by norm_num,by norm_num⟩
  refine line_test (by norm_num) (by norm_num) z (by norm_num) (by norm_num)
    (power_upper 15 2 843 290 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 625 492 126 365 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 625 133 730 327 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (diagonal_value (by norm_num) (by norm_num)
      (power_upper 2000 1651 70 253 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_lower 2000 349 539 214 (by norm_num) (by decide) (by decide) (by decide +kernel)))
    (by norm_num) (by norm_num)

end Frankl.AdjacentGap
