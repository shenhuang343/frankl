module

public import Frankl.Fourth01Part1
public import Frankl.Fourth01Part2
public import Frankl.Fourth01Part3

/-!
# Low maximum and first interval
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 10000000 in
lemma zone01
    (r : Data h d d s m l N t u W H J)
    (p : First h d d s m t a b H)
    (s2 : 0 ≤ s-2*d)
    (dL : 0 ≤ d) (dU : d ≤ 1/4) : False := by
  rcases le_total (h) (1/2) with cut1|cut1
  · rcases le_total (h+d) (1/2) with cut2|cut2
    · rcases le_total (h-d) (1/4) with cut3|cut3
      · rcases le_total (d) (1/8) with cut4|cut4
        · exact cell01x1 r p s2
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
        · rcases le_total (h-d) (1/8) with cut5|cut5
          · rcases le_total (d) (3/16) with cut6|cut6
            · exact cell01x2 r p s2
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · exact cell01x3 r p s2
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
          · exact cell01x4 r p s2
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
      · exact cell01x5 r p s2
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
    · rcases le_total (h-d) (1/4) with cut3|cut3
      · rcases le_total (h) (3/8) with cut4|cut4
        · rcases le_total (h-d) (1/8) with cut5|cut5
          · rcases le_total (h) (1/3) with cut6|cut6
            · rcases le_total (h) (7/24) with cut7|cut7
              · exact cell01x6 r p s2
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
              · exact cell01x7 r p s2
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
            · exact cell01x8 r p s2
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
          · exact cell01x9 r p s2
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
        · rcases le_total (h+d) (5/8) with cut5|cut5
          · exact cell01x10 r p s2
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5])
          · rcases le_total (h) (7/16) with cut6|cut6
            · exact cell01x11 r p s2
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · exact cell01x12 r p s2
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4,cut5,cut6])
      · exact cell01x13 r p s2
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
  · rcases le_total (h-d) (1/2) with cut2|cut2
    · rcases le_total (h+d) (2/3) with cut3|cut3
      · exact cell01x14 r p s2
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3])
      · rcases le_total (h) (7/12) with cut4|cut4
        · exact cell01x15 r p s2
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
        · exact cell01x16 r p s2
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2,cut3,cut4])
    · exact cell01x17 r p s2
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU,cut1,cut2])

end Frankl.QuarterFC
