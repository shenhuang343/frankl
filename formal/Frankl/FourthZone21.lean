module

public import Frankl.Fourth21Part1
public import Frankl.Fourth21Part2

/-!
# Large maximum and first interval
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 10000000 in
lemma zone21
    (r : Data h d (1/2-d) s m l N t u W H J)
    (p : First h d (1/2-d) s m t a b H)
    (g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_dL : 1/3 ≤ d) (_dU : d ≤ 1/2) : False := by
  rcases le_total (h) (1/2) with cut1|cut1
  · rcases le_total (h+d) (5/6) with cut2|cut2
    · rcases le_total (h) (5/12) with cut3|cut3
      · rcases le_total (h+d) (3/4) with cut4|cut4
        · rcases le_total (h) (3/8) with cut5|cut5
          · rcases le_total (h+d) (17/24) with cut6|cut6
            · exact cell21x1 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · exact cell21x2 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
          · exact cell21x3 r p g
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
        · exact cell21x4 r p g
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
      · exact cell21x5 r p g
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
    · exact cell21x6 r p g
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
  · rcases le_total (h-d) (1/6) with cut2|cut2
    · exact cell21x7 r p g
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
    · rcases le_total (h) (7/12) with cut3|cut3
      · exact cell21x8 r p g
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
      · rcases le_total (h-d) (1/4) with cut4|cut4
        · exact cell21x9 r p g
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
        · rcases le_total (h) (5/8) with cut5|cut5
          · exact cell21x10 r p g
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
          · rcases le_total (h-d) (7/24) with cut6|cut6
            · exact cell21x11 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · exact cell21x12 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])

end Frankl.QuarterFC
