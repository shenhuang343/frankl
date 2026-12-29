module

public import Frankl.Fourth23Part1
public import Frankl.Fourth23Part2

/-!
# Large maximum and third interval
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 10000000 in
lemma zone23
    (r : Data h d (1/2-d) s m l N t u W H J)
    (p : Last h d (1/2-d) s m t a H)
    (g : Large h d s m l t u W H J ((s-d)/7))
    (sbonus : 0 ≤ 3/4-s)
    (_dL : 1/3 ≤ d) (_dU : d ≤ 1/2) : False := by
  rcases le_total (h) (1/2) with cut1|cut1
  · rcases le_total (h+d) (5/6) with cut2|cut2
    · exact cell23x1 r p g sbonus
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
    · rcases le_total (d) (5/12) with cut3|cut3
      · exact cell23x2 r p g sbonus
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
      · rcases le_total (h+d) (11/12) with cut4|cut4
        · exact cell23x3 r p g sbonus
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
        · rcases le_total (d) (11/24) with cut5|cut5
          · exact cell23x4 r p g sbonus
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
          · rcases le_total (h+d) (23/24) with cut6|cut6
            · exact cell23x5 r p g sbonus
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · exact cell23x6 r p g sbonus
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
  · rcases le_total (h-d) (1/6) with cut2|cut2
    · rcases le_total (d) (5/12) with cut3|cut3
      · exact cell23x7 r p g sbonus
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
      · exact cell23x8 r p g sbonus
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
    · exact cell23x9 r p g sbonus
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])
        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2])

end Frankl.QuarterFC
