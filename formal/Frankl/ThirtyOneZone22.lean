module

public import Frankl.ThirtyOne22Part1
public import Frankl.ThirtyOne22Part2
public import Frankl.ThirtyOne22Part3
public import Frankl.ThirtyOne22Part4
public import Frankl.ThirtyOne22Part5
public import Frankl.ThirtyOne22Part6
public import Frankl.ThirtyOne22Part7
public import Frankl.ThirtyOne22Part8

/-!
# Large maximum and second interval
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 24000000 in
lemma block22
    (r : Sheet h d e s m l N t u W H J)
    (p : Next h d e s (m-1/64) t a b H)
    (n : Numbers d s t a H ((s-d)/2))
    (c : Remainder h d s m t H (nextScale d e s))
    (o : Remainder h d s m t H ((s-d)/3))
    (g : BigHead h d s m l t u W J)
    (ee : 0 ≤ (1/2-d)-e)
    (_dL : 5/16 ≤ d) (_dU : d ≤ 1/2) : False := by
  rcases le_total (h) (1/2) with _cut1|_cut1
  · rcases le_total (h+d) (5/6) with _cut2|_cut2
    · rcases le_total (h) (5/12) with _cut3|_cut3
      · rcases le_total (h+d) (3/4) with _cut4|_cut4
        · rcases le_total (h) (3/8) with _cut5|_cut5
          · rcases le_total (h+d) (2/3) with _cut6|_cut6
            · exact pay22x1 r p n c o g ee
                (by linarith only [_dL,r.p_d2]) (by linarith only [_dL,_cut6])
                _dL (by linarith only [r.p_d2,_cut6])
                r.p_d2 (by linarith only [_dL,_cut6])
                (by linarith only [_dL,r.p_d2]) _cut6
            · rcases le_total (d) (1/3) with _cut7|_cut7
              · exact pay22x2 r p n c o g ee
                  (by linarith only [r.p_d2,_cut6]) _cut5
                  _dL _cut7
                  r.p_d2 (by linarith only [_dL,_cut5])
                  _cut6 (by linarith only [_cut5,_cut7])
              · rcases le_total (t) (-1/32) with _cut8|_cut8
                · exact pay22x3 r p n c o g ee (by linarith only [_cut8])
                    (by linarith only [r.p_d2,_cut6]) _cut5
                    _cut7 (by linarith only [r.p_d2,_cut4])
                    r.p_d2 (by linarith only [_cut5,_cut7])
                    _cut6 _cut4
                · exact pay22x4 r p n c o g ee (by linarith only [_cut8])
                    (by linarith only [r.p_d2,_cut6]) _cut5
                    _cut7 (by linarith only [r.p_d2,_cut4])
                    r.p_d2 (by linarith only [_cut5,_cut7])
                    _cut6 _cut4
          · rcases le_total (d) (1/3) with _cut6|_cut6
            · exact pay22x5 r p n c o g ee
                _cut5 _cut3
                _dL _cut6
                (by linarith only [_cut5,_cut6]) (by linarith only [_dL,_cut3])
                (by linarith only [_dL,_cut5]) _cut4
            · rcases le_total (h-d) (1/24) with _cut7|_cut7
              · rcases le_total (t) (-1/32) with _cut8|_cut8
                · exact pay22x6 r p n c o g ee (by linarith only [_cut8])
                    _cut5 (by linarith only [_cut4,_cut7])
                    _cut6 (by linarith only [r.p_d2,_cut4])
                    r.p_d2 _cut7
                    (by linarith only [_cut5,_cut6]) _cut4
                · exact pay22x7 r p n c o g ee (by linarith only [_cut8])
                    _cut5 (by linarith only [_cut4,_cut7])
                    _cut6 (by linarith only [r.p_d2,_cut4])
                    r.p_d2 _cut7
                    (by linarith only [_cut5,_cut6]) _cut4
              · exact pay22x8 r p n c o g ee
                  _cut5 _cut3
                  _cut6 (by linarith only [_cut4,_cut7])
                  _cut7 (by linarith only [_cut3,_cut6])
                  (by linarith only [_cut5,_cut6]) _cut4
        · rcases le_total (d) (3/8) with _cut5|_cut5
          · rcases le_total (h-d) (1/24) with _cut6|_cut6
            · rcases le_total (t) (-1/32) with _cut7|_cut7
              · exact pay22x9 r p n c o g ee (by linarith only [_cut7])
                  (by linarith only [r.p_d2,_cut4]) _cut3
                  (by linarith only [_cut4,_cut6]) _cut5
                  r.p_d2 _cut6
                  _cut4 (by linarith only [_cut3,_cut5])
              · exact pay22x10 r p n c o g ee (by linarith only [_cut7])
                  (by linarith only [r.p_d2,_cut4]) _cut3
                  (by linarith only [_cut4,_cut6]) _cut5
                  r.p_d2 _cut6
                  _cut4 (by linarith only [_cut3,_cut5])
            · exact pay22x11 r p n c o g ee
                (by linarith only [_cut4,_cut6]) _cut3
                (by linarith only [_cut3,_cut4]) _cut5
                _cut6 (by linarith only [_cut3,_cut4])
                _cut4 (by linarith only [_cut3,_cut5])
          · exact pay22x12 r p n c o g ee
              (by linarith only [r.p_d2,_cut4]) _cut3
              _cut5 (by linarith only [r.p_d2,_cut2])
              r.p_d2 (by linarith only [_cut3,_cut5])
              _cut4 _cut2
      · rcases le_total (h-d) (1/12) with _cut4|_cut4
        · exact pay22x13 r p n c o g ee
            _cut3 (by linarith only [_cut2,_cut4])
            (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d2,_cut2])
            r.p_d2 _cut4
            (by linarith only [_cut3,_cut4]) _cut2
        · exact pay22x14 r p n c o g ee
            _cut3 _cut1
            _dL (by linarith only [_cut2,_cut4])
            _cut4 (by linarith only [_dL,_cut1])
            (by linarith only [_dL,_cut3]) _cut2
    · rcases le_total (d) (5/12) with _cut3|_cut3
      · exact pay22x15 r p n c o g ee
          (by linarith only [r.p_d2,_cut2]) _cut1
          (by linarith only [_cut1,_cut2]) _cut3
          r.p_d2 (by linarith only [_cut1,_cut2])
          _cut2 (by linarith only [_cut1,_cut3])
      · rcases le_total (t) (-1/32) with _cut4|_cut4
        · exact pay22x16 r p n c o g ee (by linarith only [_cut4])
            (by linarith only [r.p_d2,_cut2]) _cut1
            _cut3 _dU
            r.p_d2 (by linarith only [_cut1,_cut3])
            _cut2 (by linarith only [r.p_d3])
        · exact pay22x17 r p n c o g ee (by linarith only [_cut4])
            (by linarith only [r.p_d2,_cut2]) _cut1
            _cut3 _dU
            r.p_d2 (by linarith only [_cut1,_cut3])
            _cut2 (by linarith only [r.p_d3])
  · rcases le_total (h-d) (1/6) with _cut2|_cut2
    · rcases le_total (d) (5/12) with _cut3|_cut3
      · exact pay22x18 r p n c o g ee
          _cut1 (by linarith only [r.p_d3,_cut2])
          (by linarith only [_cut1,_cut2]) _cut3
          (by linarith only [_cut1,_cut3]) _cut2
          (by linarith only [_cut1,_cut2]) (by linarith only [r.p_d3])
      · rcases le_total (t) (-1/32) with _cut4|_cut4
        · exact pay22x19 r p n c o g ee (by linarith only [_cut4])
            _cut1 (by linarith only [r.p_d3,_cut2])
            _cut3 _dU
            r.p_d2 _cut2
            (by linarith only [_cut1,_cut3]) (by linarith only [r.p_d3])
        · exact pay22x20 r p n c o g ee (by linarith only [_cut4])
            _cut1 (by linarith only [r.p_d3,_cut2])
            _cut3 _dU
            r.p_d2 _cut2
            (by linarith only [_cut1,_cut3]) (by linarith only [r.p_d3])
    · rcases le_total (h) (7/12) with _cut3|_cut3
      · rcases le_total (h+d) (11/12) with _cut4|_cut4
        · exact pay22x21 r p n c o g ee
            _cut1 _cut3
            _dL (by linarith only [_cut2,_cut4])
            _cut2 (by linarith only [_dL,_cut3])
            (by linarith only [_dL,_cut1]) _cut4
        · exact pay22x22 r p n c o g ee
            (by linarith only [_cut2,_cut4]) _cut3
            (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d3,_cut2])
            _cut2 (by linarith only [_cut3,_cut4])
            _cut4 (by linarith only [r.p_d3])
      · rcases le_total (h-d) (1/4) with _cut4|_cut4
        · rcases le_total (d) (3/8) with _cut5|_cut5
          · rcases le_total (h+d) (23/24) with _cut6|_cut6
            · exact pay22x23 r p n c o g ee
                _cut3 (by linarith only [_cut4,_cut6])
                (by linarith only [_cut3,_cut4]) _cut5
                (by linarith only [_cut3,_cut5]) _cut4
                (by linarith only [_cut3,_cut4]) _cut6
            · rcases le_total (h) (29/48) with _cut7|_cut7
              · exact pay22x24 r p n c o g ee
                  _cut3 _cut7
                  (by linarith only [_cut4,_cut6]) _cut5
                  (by linarith only [_cut3,_cut5]) _cut4
                  _cut6 (by linarith only [_cut5,_cut7])
              · rcases le_total (h+d) (47/48) with _cut8|_cut8
                · rcases le_total (t) (-1/32) with _cut9|_cut9
                  · exact pay22x25 r p n c o g ee (by linarith only [_cut9])
                      _cut7 (by linarith only [_cut4,_cut8])
                      (by linarith only [_cut4,_cut6]) _cut5
                      (by linarith only [_cut5,_cut7]) _cut4
                      _cut6 _cut8
                  · exact pay22x26 r p n c o g ee (by linarith only [_cut9])
                      _cut7 (by linarith only [_cut4,_cut8])
                      (by linarith only [_cut4,_cut6]) _cut5
                      (by linarith only [_cut5,_cut7]) _cut4
                      _cut6 _cut8
                · rcases le_total (t) (-1/32) with _cut9|_cut9
                  · exact pay22x27 r p n c o g ee (by linarith only [_cut9])
                      _cut7 (by linarith only [r.p_d3,_cut4])
                      (by linarith only [_cut4,_cut8]) _cut5
                      (by linarith only [_cut5,_cut7]) _cut4
                      _cut8 (by linarith only [r.p_d3])
                  · exact pay22x28 r p n c o g ee (by linarith only [_cut9])
                      _cut7 (by linarith only [r.p_d3,_cut4])
                      (by linarith only [_cut4,_cut8]) _cut5
                      (by linarith only [_cut5,_cut7]) _cut4
                      _cut8 (by linarith only [r.p_d3])
          · rcases le_total (h-d) (5/24) with _cut6|_cut6
            · rcases le_total (t) (-1/32) with _cut7|_cut7
              · exact pay22x29 r p n c o g ee (by linarith only [_cut7])
                  _cut3 (by linarith only [r.p_d3,_cut6])
                  _cut5 (by linarith only [r.p_d3,_cut2])
                  _cut2 _cut6
                  (by linarith only [_cut3,_cut5]) (by linarith only [r.p_d3])
              · exact pay22x30 r p n c o g ee (by linarith only [_cut7])
                  _cut3 (by linarith only [r.p_d3,_cut6])
                  _cut5 (by linarith only [r.p_d3,_cut2])
                  _cut2 _cut6
                  (by linarith only [_cut3,_cut5]) (by linarith only [r.p_d3])
            · rcases le_total (t) (-1/32) with _cut7|_cut7
              · exact pay22x31 r p n c o g ee (by linarith only [_cut7])
                  _cut3 (by linarith only [r.p_d3,_cut4])
                  _cut5 (by linarith only [r.p_d3,_cut6])
                  _cut6 _cut4
                  (by linarith only [_cut3,_cut5]) (by linarith only [r.p_d3])
              · exact pay22x32 r p n c o g ee (by linarith only [_cut7])
                  _cut3 (by linarith only [r.p_d3,_cut4])
                  _cut5 (by linarith only [r.p_d3,_cut6])
                  _cut6 _cut4
                  (by linarith only [_cut3,_cut5]) (by linarith only [r.p_d3])
        · rcases le_total (h) (5/8) with _cut5|_cut5
          · rcases le_total (d) (1/3) with _cut6|_cut6
            · exact pay22x33 r p n c o g ee
                _cut3 _cut5
                _dL _cut6
                _cut4 (by linarith only [_dL,_cut5])
                (by linarith only [_dL,_cut3]) (by linarith only [_cut5,_cut6])
            · rcases le_total (h+d) (23/24) with _cut7|_cut7
              · exact pay22x34 r p n c o g ee
                  _cut3 _cut5
                  _cut6 (by linarith only [_cut4,_cut7])
                  _cut4 (by linarith only [_cut5,_cut6])
                  (by linarith only [_cut3,_cut6]) _cut7
              · rcases le_total (d) (17/48) with _cut8|_cut8
                · exact pay22x35 r p n c o g ee
                    (by linarith only [_cut4,_cut7]) _cut5
                    _cut6 _cut8
                    _cut4 (by linarith only [_cut5,_cut6])
                    _cut7 (by linarith only [_cut5,_cut8])
                · rcases le_total (h+d) (47/48) with _cut9|_cut9
                  · rcases le_total (t) (-1/32) with _cut10|_cut10
                    · exact pay22x36 r p n c o g ee (by linarith only [_cut10])
                        (by linarith only [_cut4,_cut7]) _cut5
                        _cut8 (by linarith only [_cut4,_cut9])
                        _cut4 (by linarith only [_cut5,_cut8])
                        _cut7 _cut9
                    · exact pay22x37 r p n c o g ee (by linarith only [_cut10])
                        (by linarith only [_cut4,_cut7]) _cut5
                        _cut8 (by linarith only [_cut4,_cut9])
                        _cut4 (by linarith only [_cut5,_cut8])
                        _cut7 _cut9
                  · rcases le_total (t) (-1/32) with _cut10|_cut10
                    · exact pay22x38 r p n c o g ee (by linarith only [_cut10])
                        (by linarith only [_cut4,_cut9]) _cut5
                        _cut8 (by linarith only [r.p_d3,_cut4])
                        _cut4 (by linarith only [_cut5,_cut8])
                        _cut9 (by linarith only [r.p_d3])
                    · exact pay22x39 r p n c o g ee (by linarith only [_cut10])
                        (by linarith only [_cut4,_cut9]) _cut5
                        _cut8 (by linarith only [r.p_d3,_cut4])
                        _cut4 (by linarith only [_cut5,_cut8])
                        _cut9 (by linarith only [r.p_d3])
          · rcases le_total (d) (1/3) with _cut6|_cut6
            · exact pay22x40 r p n c o g ee
                _cut5 (by linarith only [r.p_hmax])
                _dL _cut6
                (by linarith only [_cut5,_cut6]) (by linarith only [r.p_hmax,_dL])
                (by linarith only [_dL,_cut5]) (by linarith only [r.p_d3])
            · rcases le_total (h-d) (7/24) with _cut7|_cut7
              · rcases le_total (d) (17/48) with _cut8|_cut8
                · rcases le_total (t) (-1/32) with _cut9|_cut9
                  · exact pay22x41 r p n c o g ee (by linarith only [_cut9])
                      _cut5 (by linarith only [r.p_d3,_cut7])
                      _cut6 _cut8
                      (by linarith only [_cut5,_cut8]) _cut7
                      (by linarith only [_cut5,_cut6]) (by linarith only [r.p_d3])
                  · exact pay22x42 r p n c o g ee (by linarith only [_cut9])
                      _cut5 (by linarith only [r.p_d3,_cut7])
                      _cut6 _cut8
                      (by linarith only [_cut5,_cut8]) _cut7
                      (by linarith only [_cut5,_cut6]) (by linarith only [r.p_d3])
                · rcases le_total (t) (-1/32) with _cut9|_cut9
                  · exact pay22x43 r p n c o g ee (by linarith only [_cut9])
                      _cut5 (by linarith only [r.p_d3,_cut7])
                      _cut8 (by linarith only [r.p_d3,_cut4])
                      _cut4 _cut7
                      (by linarith only [_cut5,_cut8]) (by linarith only [r.p_d3])
                  · exact pay22x44 r p n c o g ee (by linarith only [_cut9])
                      _cut5 (by linarith only [r.p_d3,_cut7])
                      _cut8 (by linarith only [r.p_d3,_cut4])
                      _cut4 _cut7
                      (by linarith only [_cut5,_cut8]) (by linarith only [r.p_d3])
              · rcases le_total (t) (-1/32) with _cut8|_cut8
                · exact pay22x45 r p n c o g ee (by linarith only [_cut8])
                    _cut5 (by linarith only [r.p_hmax])
                    _cut6 (by linarith only [r.p_d3,_cut7])
                    _cut7 (by linarith only [r.p_hmax,_cut6])
                    (by linarith only [_cut5,_cut6]) (by linarith only [r.p_d3])
                · exact pay22x46 r p n c o g ee (by linarith only [_cut8])
                    _cut5 (by linarith only [r.p_hmax])
                    _cut6 (by linarith only [r.p_d3,_cut7])
                    _cut7 (by linarith only [r.p_hmax,_cut6])
                    (by linarith only [_cut5,_cut6]) (by linarith only [r.p_d3])

end Frankl.NearQuarter
