module

public import Frankl.ThirtyOne21Part1
public import Frankl.ThirtyOne21Part2
public import Frankl.ThirtyOne21Part3
public import Frankl.ThirtyOne21Part4

/-!
# Large maximum and first interval
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 24000000 in
lemma block21
    (r : Sheet h d e s m l N t u W H J)
    (p : First h d e s (m-1/64) t a b H)
    (n : Numbers d s t a H ((s-d)/1))
    (c : Remainder h d s m t H (firstScale d e s))
    (o : Remainder h d s m t H (s-d))
    (g : BigHead h d s m l t u W J)
    (ee : 0 ≤ (1/2-d)-e)
    (_dL : 5/16 ≤ d) (_dU : d ≤ 1/2) : False := by
  rcases le_total (h) (1/2) with _cut1|_cut1
  · rcases le_total (h+d) (5/6) with _cut2|_cut2
    · rcases le_total (h) (5/12) with _cut3|_cut3
      · rcases le_total (h+d) (3/4) with _cut4|_cut4
        · rcases le_total (h) (3/8) with _cut5|_cut5
          · rcases le_total (h+d) (2/3) with _cut6|_cut6
            · exact pay21x1 r p n c o g ee
                (by linarith only [_dL,r.p_d2]) (by linarith only [_dL,_cut6])
                _dL (by linarith only [r.p_d2,_cut6])
                r.p_d2 (by linarith only [_dL,_cut6])
                (by linarith only [_dL,r.p_d2]) _cut6
            · rcases le_total (t) (-1/32) with _cut7|_cut7
              · exact pay21x2 r p n c o g ee (by linarith only [_cut7])
                  (by linarith only [r.p_d2,_cut6]) _cut5
                  _dL (by linarith only [r.p_d2,_cut4])
                  r.p_d2 (by linarith only [_dL,_cut5])
                  _cut6 _cut4
              · exact pay21x3 r p n c o g ee (by linarith only [_cut7])
                  (by linarith only [r.p_d2,_cut6]) _cut5
                  _dL (by linarith only [r.p_d2,_cut4])
                  r.p_d2 (by linarith only [_dL,_cut5])
                  _cut6 _cut4
          · exact pay21x4 r p n c o g ee
              _cut5 _cut3
              _dL (by linarith only [r.p_d2,_cut4])
              r.p_d2 (by linarith only [_dL,_cut3])
              (by linarith only [_dL,_cut5]) _cut4
        · exact pay21x5 r p n c o g ee
            (by linarith only [r.p_d2,_cut4]) _cut3
            (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d2,_cut2])
            r.p_d2 (by linarith only [_cut3,_cut4])
            _cut4 _cut2
      · rcases le_total (h-d) (1/12) with _cut4|_cut4
        · exact pay21x6 r p n c o g ee
            _cut3 (by linarith only [_cut2,_cut4])
            (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d2,_cut2])
            r.p_d2 _cut4
            (by linarith only [_cut3,_cut4]) _cut2
        · exact pay21x7 r p n c o g ee
            _cut3 _cut1
            _dL (by linarith only [_cut2,_cut4])
            _cut4 (by linarith only [_dL,_cut1])
            (by linarith only [_dL,_cut3]) _cut2
    · rcases le_total (t) (-1/32) with _cut3|_cut3
      · exact pay21x8 r p n c o g ee (by linarith only [_cut3])
          (by linarith only [r.p_d2,_cut2]) _cut1
          (by linarith only [_cut1,_cut2]) _dU
          r.p_d2 (by linarith only [_cut1,_cut2])
          _cut2 (by linarith only [r.p_d3])
      · exact pay21x9 r p n c o g ee (by linarith only [_cut3])
          (by linarith only [r.p_d2,_cut2]) _cut1
          (by linarith only [_cut1,_cut2]) _dU
          r.p_d2 (by linarith only [_cut1,_cut2])
          _cut2 (by linarith only [r.p_d3])
  · rcases le_total (h-d) (1/6) with _cut2|_cut2
    · rcases le_total (t) (-1/32) with _cut3|_cut3
      · exact pay21x10 r p n c o g ee (by linarith only [_cut3])
          _cut1 (by linarith only [r.p_d3,_cut2])
          (by linarith only [_cut1,_cut2]) _dU
          r.p_d2 _cut2
          (by linarith only [_cut1,_cut2]) (by linarith only [r.p_d3])
      · exact pay21x11 r p n c o g ee (by linarith only [_cut3])
          _cut1 (by linarith only [r.p_d3,_cut2])
          (by linarith only [_cut1,_cut2]) _dU
          r.p_d2 _cut2
          (by linarith only [_cut1,_cut2]) (by linarith only [r.p_d3])
    · rcases le_total (h) (7/12) with _cut3|_cut3
      · rcases le_total (t) (-1/32) with _cut4|_cut4
        · exact pay21x12 r p n c o g ee (by linarith only [_cut4])
            _cut1 _cut3
            _dL (by linarith only [r.p_d3,_cut2])
            _cut2 (by linarith only [_dL,_cut3])
            (by linarith only [_dL,_cut1]) (by linarith only [r.p_d3])
        · exact pay21x13 r p n c o g ee (by linarith only [_cut4])
            _cut1 _cut3
            _dL (by linarith only [r.p_d3,_cut2])
            _cut2 (by linarith only [_dL,_cut3])
            (by linarith only [_dL,_cut1]) (by linarith only [r.p_d3])
      · rcases le_total (h-d) (1/4) with _cut4|_cut4
        · rcases le_total (t) (-1/32) with _cut5|_cut5
          · exact pay21x14 r p n c o g ee (by linarith only [_cut5])
              _cut3 (by linarith only [r.p_d3,_cut4])
              (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d3,_cut2])
              _cut2 _cut4
              (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d3])
          · exact pay21x15 r p n c o g ee (by linarith only [_cut5])
              _cut3 (by linarith only [r.p_d3,_cut4])
              (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d3,_cut2])
              _cut2 _cut4
              (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d3])
        · rcases le_total (h) (5/8) with _cut5|_cut5
          · rcases le_total (t) (-1/32) with _cut6|_cut6
            · exact pay21x16 r p n c o g ee (by linarith only [_cut6])
                _cut3 _cut5
                _dL (by linarith only [r.p_d3,_cut4])
                _cut4 (by linarith only [_dL,_cut5])
                (by linarith only [_dL,_cut3]) (by linarith only [r.p_d3])
            · exact pay21x17 r p n c o g ee (by linarith only [_cut6])
                _cut3 _cut5
                _dL (by linarith only [r.p_d3,_cut4])
                _cut4 (by linarith only [_dL,_cut5])
                (by linarith only [_dL,_cut3]) (by linarith only [r.p_d3])
          · rcases le_total (d) (1/3) with _cut6|_cut6
            · exact pay21x18 r p n c o g ee
                _cut5 (by linarith only [r.p_hmax])
                _dL _cut6
                (by linarith only [_cut5,_cut6]) (by linarith only [r.p_hmax,_dL])
                (by linarith only [_dL,_cut5]) (by linarith only [r.p_d3])
            · rcases le_total (t) (-1/32) with _cut7|_cut7
              · exact pay21x19 r p n c o g ee (by linarith only [_cut7])
                  _cut5 (by linarith only [r.p_hmax])
                  _cut6 (by linarith only [r.p_d3,_cut4])
                  _cut4 (by linarith only [r.p_hmax,_cut6])
                  (by linarith only [_cut5,_cut6]) (by linarith only [r.p_d3])
              · exact pay21x20 r p n c o g ee (by linarith only [_cut7])
                  _cut5 (by linarith only [r.p_hmax])
                  _cut6 (by linarith only [r.p_d3,_cut4])
                  _cut4 (by linarith only [r.p_hmax,_cut6])
                  (by linarith only [_cut5,_cut6]) (by linarith only [r.p_d3])

end Frankl.NearQuarter
