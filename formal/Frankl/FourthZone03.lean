module

public import Frankl.Fourth03Part1
public import Frankl.Fourth03Part2
public import Frankl.Fourth03Part3

/-!
# Low maximum and third interval
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 10000000 in
lemma zone03
    (r : Data h d d s m l N t u W H J)
    (p : Last h d d s m t a H)
    (s2 : 0 ≤ s-2*d)
    (dL : 0 ≤ d) (dU : d ≤ 1/4) : False := by
  rcases le_total (h) (1/2) with cut1|cut1
  · rcases le_total (h+d) (1/2) with cut2|cut2
    · exact cell03x1 r p s2
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
    · rcases le_total (h-d) (1/4) with cut3|cut3
      · rcases le_total (h) (3/8) with cut4|cut4
        · exact cell03x2 r p s2
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
        · rcases le_total (h+d) (5/8) with cut5|cut5
          · rcases le_total (d) (3/16) with cut6|cut6
            · exact cell03x3 r p s2
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · exact cell03x4 r p s2
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
          · exact cell03x5 r p s2
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
      · rcases le_total (d) (1/8) with cut4|cut4
        · exact cell03x6 r p s2
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
        · rcases le_total (h+d) (5/8) with cut5|cut5
          · exact cell03x7 r p s2
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
          · rcases le_total (d) (3/16) with cut6|cut6
            · exact cell03x8 r p s2
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · exact cell03x9 r p s2
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
  · rcases le_total (h-d) (1/2) with cut2|cut2
    · rcases le_total (h+d) (2/3) with cut3|cut3
      · exact cell03x10 r p s2
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
      · rcases le_total (h) (7/12) with cut4|cut4
        · exact cell03x11 r p s2
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
        · rcases le_total (d) (1/6) with cut5|cut5
          · exact cell03x12 r p s2
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
          · exact cell03x13 r p s2
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
    · exact cell03x14 r p s2
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])

end Frankl.QuarterFC
