module

public import Frankl.Fourth22Part1
public import Frankl.Fourth22Part2
public import Frankl.Fourth22Part3
public import Frankl.Fourth22Part4
public import Frankl.Fourth22Part5
public import Frankl.Fourth22Part6
public import Frankl.Fourth22Part7

/-!
# Large maximum and second interval
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 10000000 in
lemma zone22
    (r : Data h d (1/2-d) s m l N t u W H J)
    (p : Next h d (1/2-d) s m t a b H)
    (g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_dL : 1/3 ≤ d) (_dU : d ≤ 1/2) : False := by
  rcases le_total (h) (1/2) with cut1|cut1
  · rcases le_total (h+d) (5/6) with cut2|cut2
    · rcases le_total (h) (5/12) with cut3|cut3
      · rcases le_total (h+d) (3/4) with cut4|cut4
        · rcases le_total (h) (3/8) with cut5|cut5
          · rcases le_total (h+d) (17/24) with cut6|cut6
            · exact cell22x1 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · rcases le_total (d) (17/48) with cut7|cut7
              · exact cell22x2 r p g
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
              · rcases le_total (h+d) (35/48) with cut8|cut8
                · exact cell22x3 r p g
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                · rcases le_total (d) (35/96) with cut9|cut9
                  · exact cell22x4 r p g
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                  · rcases le_total (h+d) (71/96) with cut10|cut10
                    · exact cell22x5 r p g
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                    · rcases le_total (d) (71/192) with cut11|cut11
                      · exact cell22x6 r p g
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                      · exact cell22x7 r p g
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
          · rcases le_total (h-d) (1/24) with cut6|cut6
            · rcases le_total (d) (17/48) with cut7|cut7
              · exact cell22x8 r p g
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
              · rcases le_total (h-d) (1/48) with cut8|cut8
                · rcases le_total (d) (35/96) with cut9|cut9
                  · exact cell22x9 r p g
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                  · rcases le_total (h-d) (1/96) with cut10|cut10
                    · rcases le_total (d) (71/192) with cut11|cut11
                      · exact cell22x10 r p g
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                      · rcases le_total (h-d) (1/192) with cut12|cut12
                        · exact cell22x11 r p g
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                        · exact cell22x12 r p g
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                    · exact cell22x13 r p g
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                · exact cell22x14 r p g
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
            · exact cell22x15 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
        · rcases le_total (d) (3/8) with cut5|cut5
          · rcases le_total (h-d) (1/24) with cut6|cut6
            · rcases le_total (h) (19/48) with cut7|cut7
              · rcases le_total (h-d) (1/48) with cut8|cut8
                · rcases le_total (h) (37/96) with cut9|cut9
                  · rcases le_total (h-d) (1/96) with cut10|cut10
                    · rcases le_total (h) (73/192) with cut11|cut11
                      · rcases le_total (h-d) (1/192) with cut12|cut12
                        · exact cell22x16 r p g
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                        · exact cell22x17 r p g
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11,cut12])
                      · exact cell22x18 r p g
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10,cut11])
                    · exact cell22x19 r p g
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                        (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9,cut10])
                  · exact cell22x20 r p g
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                      (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8,cut9])
                · exact cell22x21 r p g
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
                    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7,cut8])
              · exact cell22x22 r p g
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
            · exact cell22x23 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
          · rcases le_total (h+d) (19/24) with cut6|cut6
            · rcases le_total (h) (19/48) with cut7|cut7
              · exact cell22x24 r p g
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
              · exact cell22x25 r p g
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
            · exact cell22x26 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
      · exact cell22x27 r p g
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
    · rcases le_total (d) (5/12) with cut3|cut3
      · exact cell22x28 r p g
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
      · rcases le_total (h+d) (11/12) with cut4|cut4
        · exact cell22x29 r p g
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
        · exact cell22x30 r p g
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
            (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4])
  · rcases le_total (h-d) (1/6) with cut2|cut2
    · rcases le_total (d) (5/12) with cut3|cut3
      · exact cell22x31 r p g
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
      · exact cell22x32 r p g
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
    · rcases le_total (h) (7/12) with cut3|cut3
      · exact cell22x33 r p g
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
          (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3])
      · rcases le_total (h-d) (1/4) with cut4|cut4
        · rcases le_total (d) (3/8) with cut5|cut5
          · rcases le_total (h+d) (23/24) with cut6|cut6
            · exact cell22x34 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · exact cell22x35 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
          · exact cell22x36 r p g
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
              (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5])
        · rcases le_total (h) (5/8) with cut5|cut5
          · rcases le_total (h+d) (23/24) with cut6|cut6
            · exact cell22x37 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
            · rcases le_total (d) (17/48) with cut7|cut7
              · exact cell22x38 r p g
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
              · exact cell22x39 r p g
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
          · rcases le_total (h-d) (7/24) with cut6|cut6
            · rcases le_total (d) (17/48) with cut7|cut7
              · exact cell22x40 r p g
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
              · exact cell22x41 r p g
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
                  (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6,cut7])
            · exact cell22x42 r p g
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])
                (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU,cut1,cut2,cut3,cut4,cut5,cut6])

end Frankl.QuarterFC
