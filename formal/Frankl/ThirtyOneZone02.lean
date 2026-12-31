module

public import Frankl.ThirtyOne02Part1
public import Frankl.ThirtyOne02Part2
public import Frankl.ThirtyOne02Part3
public import Frankl.ThirtyOne02Part4
public import Frankl.ThirtyOne02Part5
public import Frankl.ThirtyOne02Part6
public import Frankl.ThirtyOne02Part7
public import Frankl.ThirtyOne02Part8
public import Frankl.ThirtyOne02Part9
public import Frankl.ThirtyOne02Part10

/-!
# Low maximum and second interval
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 24000000 in
lemma block02
    (r : Sheet h d e s m l N t u W H J)
    (p : Next h d e s (m-1/64) t a b H)
    (n : Numbers d s t a H ((s-d)/2))
    (c : Remainder h d s m t H (nextScale d e s))
    (o : Remainder h d s m t H ((s-d)/3))
    (g : SmallHead h d e s m t W H)
    (ee : 0 ≤ d-e)
    (_dL : 0 ≤ d) (_dU : d ≤ 1/4) : False := by
  rcases le_total (h) (1/2) with _cut1|_cut1
  · rcases le_total (h+d) (1/2) with _cut2|_cut2
    · rcases le_total (h-d) (1/4) with _cut3|_cut3
      · rcases le_total (d) (1/8) with _cut4|_cut4
        · exact pay02x1 r p n c o g ee
            r.hbase (by linarith only [_cut2,_cut3])
            _dL _cut4
            (by linarith only [r.hbase,_cut4]) _cut3
            (by linarith only [r.hbase,_dL]) _cut2
        · rcases le_total (h-d) (1/8) with _cut5|_cut5
          · rcases le_total (d) (3/16) with _cut6|_cut6
            · exact pay02x2 r p n c o g ee
                r.hbase (by linarith only [_cut2,_cut5])
                _cut4 _cut6
                (by linarith only [r.hbase,_cut6]) _cut5
                (by linarith only [r.hbase,_cut4]) _cut2
            · rcases le_total (h-d) (1/16) with _cut7|_cut7
              · rcases le_total (d) (7/32) with _cut8|_cut8
                · rcases le_total (t) (-1/32) with _cut9|_cut9
                  · exact pay02x3 r p n c o g ee (by linarith only [_cut9])
                      r.hbase (by linarith only [_cut2,_cut7])
                      _cut6 _cut8
                      (by linarith only [r.hbase,_cut8]) _cut7
                      (by linarith only [r.hbase,_cut6]) _cut2
                  · exact pay02x4 r p n c o g ee (by linarith only [_cut9])
                      r.hbase (by linarith only [_cut2,_cut7])
                      _cut6 _cut8
                      (by linarith only [r.hbase,_cut8]) _cut7
                      (by linarith only [r.hbase,_cut6]) _cut2
                · rcases le_total (h) (1/4) with _cut9|_cut9
                  · exact pay02x5 r p n c o g ee
                      r.hbase _cut9
                      _cut8 _dU
                      r.p_d2 (by linarith only [_cut8,_cut9])
                      (by linarith only [r.hbase,_cut8]) _cut2
                  · rcases le_total (h-d) (1/32) with _cut10|_cut10
                    · exact pay02x6 r p n c o g ee
                        _cut9 (by linarith only [_cut2,_cut10])
                        _cut8 _dU
                        r.p_d2 _cut10
                        (by linarith only [_cut8,_cut9]) _cut2
                    · exact pay02x7 r p n c o g ee
                        _cut9 (by linarith only [_cut2,_cut7])
                        _cut8 (by linarith only [_cut2,_cut10])
                        _cut10 _cut7
                        (by linarith only [_cut8,_cut9]) _cut2
              · rcases le_total (h) (9/32) with _cut8|_cut8
                · rcases le_total (t) (-1/32) with _cut9|_cut9
                  · exact pay02x8 r p n c o g ee (by linarith only [_cut9])
                      (by linarith only [_cut6,_cut7]) _cut8
                      _cut6 (by linarith only [_cut2,_cut7])
                      _cut7 (by linarith only [_cut6,_cut8])
                      (by linarith only [_cut6,_cut7]) _cut2
                  · exact pay02x9 r p n c o g ee (by linarith only [_cut9])
                      (by linarith only [_cut6,_cut7]) _cut8
                      _cut6 (by linarith only [_cut2,_cut7])
                      _cut7 (by linarith only [_cut6,_cut8])
                      (by linarith only [_cut6,_cut7]) _cut2
                · exact pay02x10 r p n c o g ee
                    _cut8 (by linarith only [_cut2,_cut5])
                    _cut6 (by linarith only [_cut2,_cut7])
                    _cut7 _cut5
                    (by linarith only [_cut6,_cut8]) _cut2
          · exact pay02x11 r p n c o g ee
              (by linarith only [_cut4,_cut5]) (by linarith only [_cut2,_cut3])
              _cut4 (by linarith only [_cut2,_cut5])
              _cut5 _cut3
              (by linarith only [_cut4,_cut5]) _cut2
      · exact pay02x12 r p n c o g ee
          (by linarith only [_dL,_cut3]) _cut1
          _dL (by linarith only [_cut2,_cut3])
          _cut3 (by linarith only [_dL,_cut1])
          (by linarith only [_dL,_cut3]) _cut2
    · rcases le_total (h-d) (1/4) with _cut3|_cut3
      · rcases le_total (h) (3/8) with _cut4|_cut4
        · rcases le_total (h-d) (1/8) with _cut5|_cut5
          · rcases le_total (h) (1/3) with _cut6|_cut6
            · rcases le_total (h) (7/24) with _cut7|_cut7
              · rcases le_total (h-d) (1/24) with _cut8|_cut8
                · rcases le_total (t) (-1/32) with _cut9|_cut9
                  · exact pay02x13 r p n c o g ee (by linarith only [_cut9])
                      (by linarith only [_dU,_cut2]) _cut7
                      (by linarith only [_cut2,_cut8]) _dU
                      r.p_d2 _cut8
                      _cut2 (by linarith only [_dU,_cut7])
                  · exact pay02x14 r p n c o g ee (by linarith only [_cut9])
                      (by linarith only [_dU,_cut2]) _cut7
                      (by linarith only [_cut2,_cut8]) _dU
                      r.p_d2 _cut8
                      _cut2 (by linarith only [_dU,_cut7])
                · rcases le_total (d) (11/48) with _cut9|_cut9
                  · rcases le_total (h-d) (1/16) with _cut10|_cut10
                    · exact pay02x15 r p n c o g ee
                        (by linarith only [_cut2,_cut8]) _cut7
                        (by linarith only [_cut2,_cut10]) _cut9
                        _cut8 _cut10
                        _cut2 (by linarith only [_cut7,_cut9])
                    · rcases le_total (d) (7/32) with _cut11|_cut11
                      · exact pay02x16 r p n c o g ee
                          (by linarith only [_cut2,_cut10]) _cut7
                          (by linarith only [_cut2,_cut7]) _cut11
                          _cut10 (by linarith only [_cut2,_cut7])
                          _cut2 (by linarith only [_cut7,_cut11])
                      · exact pay02x17 r p n c o g ee
                          (by linarith only [_cut2,_cut10]) _cut7
                          _cut11 _cut9
                          _cut10 (by linarith only [_cut7,_cut11])
                          _cut2 (by linarith only [_cut7,_cut9])
                  · exact pay02x18 r p n c o g ee
                      (by linarith only [_cut2,_cut8]) _cut7
                      _cut9 _dU
                      _cut8 (by linarith only [_cut7,_cut9])
                      _cut2 (by linarith only [_dU,_cut7])
              · rcases le_total (h-d) (1/12) with _cut8|_cut8
                · rcases le_total (h) (5/16) with _cut9|_cut9
                  · rcases le_total (d) (11/48) with _cut10|_cut10
                    · rcases le_total (h+d) (25/48) with _cut11|_cut11
                      · rcases le_total (d) (7/32) with _cut12|_cut12
                        · exact pay02x19 r p n c o g ee
                            _cut7 (by linarith only [_cut8,_cut11])
                            (by linarith only [_cut2,_cut8]) _cut12
                            (by linarith only [_cut7,_cut12]) _cut8
                            _cut2 _cut11
                        · exact pay02x20 r p n c o g ee
                            _cut7 (by linarith only [_cut8,_cut11])
                            _cut12 _cut10
                            (by linarith only [_cut7,_cut10]) _cut8
                            (by linarith only [_cut7,_cut12]) _cut11
                      · exact pay02x21 r p n c o g ee
                          _cut7 _cut9
                          (by linarith only [_cut8,_cut11]) _cut10
                          (by linarith only [_cut7,_cut10]) _cut8
                          _cut11 (by linarith only [_cut8,_cut10])
                    · exact pay02x22 r p n c o g ee
                        _cut7 _cut9
                        _cut10 _dU
                        (by linarith only [_dU,_cut7]) _cut8
                        (by linarith only [_cut7,_cut10]) (by linarith only [_dU,_cut9])
                  · exact pay02x23 r p n c o g ee
                      _cut9 _cut6
                      (by linarith only [_cut8,_cut9]) _dU
                      (by linarith only [_dU,_cut9]) _cut8
                      (by linarith only [_cut8,_cut9]) (by linarith only [_dU,_cut6])
                · rcases le_total (d) (7/32) with _cut9|_cut9
                  · rcases le_total (h) (5/16) with _cut10|_cut10
                    · exact pay02x24 r p n c o g ee
                        _cut7 _cut10
                        (by linarith only [_cut2,_cut5]) _cut9
                        _cut8 _cut5
                        _cut2 (by linarith only [_cut9,_cut10])
                    · rcases le_total (h+d) (17/32) with _cut11|_cut11
                      · exact pay02x25 r p n c o g ee
                          _cut10 (by linarith only [_cut5,_cut11])
                          (by linarith only [_cut2,_cut5]) _cut9
                          (by linarith only [_cut9,_cut10]) _cut5
                          _cut2 _cut11
                      · exact pay02x26 r p n c o g ee
                          _cut10 _cut6
                          (by linarith only [_cut5,_cut11]) _cut9
                          (by linarith only [_cut9,_cut10]) _cut5
                          _cut11 (by linarith only [_cut6,_cut9])
                  · exact pay02x27 r p n c o g ee
                      (by linarith only [_cut8,_cut9]) _cut6
                      _cut9 _dU
                      _cut8 (by linarith only [_cut6,_cut9])
                      (by linarith only [_cut8,_cut9]) (by linarith only [_dU,_cut6])
            · exact pay02x28 r p n c o g ee
                _cut6 _cut4
                (by linarith only [_cut5,_cut6]) _dU
                (by linarith only [_dU,_cut6]) _cut5
                (by linarith only [_cut5,_cut6]) (by linarith only [_dU,_cut4])
          · rcases le_total (d) (3/16) with _cut6|_cut6
            · exact pay02x29 r p n c o g ee
                (by linarith only [_cut2,_cut5]) _cut4
                (by linarith only [_cut2,_cut3]) _cut6
                _cut5 _cut3
                _cut2 (by linarith only [_cut4,_cut6])
            · rcases le_total (h) (1/3) with _cut7|_cut7
              · exact pay02x30 r p n c o g ee
                  (by linarith only [_cut2,_cut5]) _cut7
                  _cut6 (by linarith only [_cut5,_cut7])
                  _cut5 (by linarith only [_cut6,_cut7])
                  _cut2 (by linarith only [_cut5,_cut7])
              · rcases le_total (h+d) (7/12) with _cut8|_cut8
                · rcases le_total (h) (17/48) with _cut9|_cut9
                  · rcases le_total (t) (-1/32) with _cut10|_cut10
                    · exact pay02x31 r p n c o g ee (by linarith only [_cut10])
                        _cut7 _cut9
                        _cut6 (by linarith only [_cut5,_cut8])
                        _cut5 (by linarith only [_cut6,_cut9])
                        (by linarith only [_cut6,_cut7]) _cut8
                    · exact pay02x32 r p n c o g ee (by linarith only [_cut10])
                        _cut7 _cut9
                        _cut6 (by linarith only [_cut5,_cut8])
                        _cut5 (by linarith only [_cut6,_cut9])
                        (by linarith only [_cut6,_cut7]) _cut8
                  · exact pay02x33 r p n c o g ee
                      _cut9 _cut4
                      _cut6 (by linarith only [_cut5,_cut8])
                      _cut5 (by linarith only [_cut4,_cut6])
                      (by linarith only [_cut6,_cut9]) _cut8
                · exact pay02x34 r p n c o g ee
                    (by linarith only [_cut5,_cut8]) _cut4
                    (by linarith only [_cut4,_cut8]) _dU
                    _cut5 (by linarith only [_cut4,_cut8])
                    _cut8 (by linarith only [_dU,_cut4])
        · rcases le_total (h+d) (5/8) with _cut5|_cut5
          · rcases le_total (d) (3/16) with _cut6|_cut6
            · exact pay02x35 r p n c o g ee
                _cut4 (by linarith only [_cut3,_cut5])
                (by linarith only [_cut2,_cut3]) _cut6
                (by linarith only [_cut4,_cut6]) _cut3
                _cut2 _cut5
            · rcases le_total (h-d) (3/16) with _cut7|_cut7
              · exact pay02x36 r p n c o g ee
                  _cut4 (by linarith only [_cut5,_cut7])
                  _cut6 _dU
                  (by linarith only [_dU,_cut4]) _cut7
                  (by linarith only [_cut4,_cut6]) _cut5
              · rcases le_total (h) (13/32) with _cut8|_cut8
                · exact pay02x37 r p n c o g ee
                    _cut4 _cut8
                    _cut6 (by linarith only [_cut5,_cut7])
                    _cut7 (by linarith only [_cut6,_cut8])
                    (by linarith only [_cut4,_cut6]) _cut5
                · rcases le_total (h-d) (7/32) with _cut9|_cut9
                  · exact pay02x38 r p n c o g ee
                      _cut8 (by linarith only [_cut5,_cut9])
                      _cut6 (by linarith only [_cut5,_cut7])
                      _cut7 _cut9
                      (by linarith only [_cut6,_cut8]) _cut5
                  · exact pay02x39 r p n c o g ee
                      _cut8 (by linarith only [_cut3,_cut5])
                      _cut6 (by linarith only [_cut5,_cut9])
                      _cut9 _cut3
                      (by linarith only [_cut6,_cut8]) _cut5
          · rcases le_total (h) (7/16) with _cut6|_cut6
            · rcases le_total (h-d) (3/16) with _cut7|_cut7
              · exact pay02x40 r p n c o g ee
                  _cut4 _cut6
                  (by linarith only [_cut5,_cut7]) _dU
                  (by linarith only [_dU,_cut4]) _cut7
                  _cut5 (by linarith only [_dU,_cut6])
              · rcases le_total (d) (7/32) with _cut8|_cut8
                · rcases le_total (h-d) (7/32) with _cut9|_cut9
                  · exact pay02x41 r p n c o g ee
                      (by linarith only [_cut5,_cut7]) _cut6
                      (by linarith only [_cut5,_cut9]) _cut8
                      _cut7 _cut9
                      _cut5 (by linarith only [_cut6,_cut8])
                  · rcases le_total (d) (13/64) with _cut10|_cut10
                    · exact pay02x42 r p n c o g ee
                        (by linarith only [_cut5,_cut9]) _cut6
                        (by linarith only [_cut3,_cut5]) _cut10
                        _cut9 _cut3
                        _cut5 (by linarith only [_cut6,_cut10])
                    · exact pay02x43 r p n c o g ee
                        (by linarith only [_cut5,_cut9]) _cut6
                        _cut10 _cut8
                        _cut9 (by linarith only [_cut6,_cut10])
                        _cut5 (by linarith only [_cut6,_cut8])
                · exact pay02x44 r p n c o g ee
                    (by linarith only [_cut5,_cut7]) _cut6
                    _cut8 _dU
                    _cut7 (by linarith only [_cut6,_cut8])
                    _cut5 (by linarith only [_dU,_cut6])
            · rcases le_total (h+d) (2/3) with _cut7|_cut7
              · rcases le_total (d) (5/24) with _cut8|_cut8
                · exact pay02x45 r p n c o g ee
                    _cut6 (by linarith only [_cut3,_cut7])
                    (by linarith only [_cut3,_cut5]) _cut8
                    (by linarith only [_cut6,_cut8]) _cut3
                    _cut5 _cut7
                · exact pay02x46 r p n c o g ee
                    _cut6 (by linarith only [_cut3,_cut7])
                    _cut8 (by linarith only [_cut6,_cut7])
                    (by linarith only [_cut6,_cut7]) _cut3
                    (by linarith only [_cut6,_cut8]) _cut7
              · exact pay02x47 r p n c o g ee
                  _cut6 _cut1
                  (by linarith only [_cut3,_cut7]) _dU
                  (by linarith only [_dU,_cut6]) _cut3
                  _cut7 (by linarith only [_dU,_cut1])
      · rcases le_total (d) (1/8) with _cut4|_cut4
        · exact pay02x48 r p n c o g ee
            (by linarith only [_cut2,_cut3]) _cut1
            _dL _cut4
            _cut3 (by linarith only [_dL,_cut1])
            _cut2 (by linarith only [_cut1,_cut4])
        · rcases le_total (h+d) (5/8) with _cut5|_cut5
          · exact pay02x49 r p n c o g ee
              (by linarith only [_cut2,_cut3]) _cut1
              _cut4 (by linarith only [_cut3,_cut5])
              _cut3 (by linarith only [_cut1,_cut4])
              _cut2 _cut5
          · rcases le_total (d) (3/16) with _cut6|_cut6
            · exact pay02x50 r p n c o g ee
                (by linarith only [_cut3,_cut5]) _cut1
                _cut4 _cut6
                _cut3 (by linarith only [_cut1,_cut4])
                _cut5 (by linarith only [_cut1,_cut6])
            · rcases le_total (h+d) (2/3) with _cut7|_cut7
              · exact pay02x51 r p n c o g ee
                  (by linarith only [_cut3,_cut5]) (by linarith only [_cut6,_cut7])
                  _cut6 (by linarith only [_cut3,_cut7])
                  _cut3 (by linarith only [_cut6,_cut7])
                  _cut5 _cut7
              · exact pay02x52 r p n c o g ee
                  (by linarith only [_cut3,_cut7]) _cut1
                  _cut6 _dU
                  _cut3 (by linarith only [_cut1,_cut6])
                  _cut7 (by linarith only [_dU,_cut1])
  · rcases le_total (h-d) (1/2) with _cut2|_cut2
    · rcases le_total (h+d) (2/3) with _cut3|_cut3
      · exact pay02x53 r p n c o g ee
          _cut1 (by linarith only [_cut2,_cut3])
          _dL (by linarith only [_cut1,_cut3])
          (by linarith only [_cut1,_cut3]) _cut2
          (by linarith only [_dL,_cut1]) _cut3
      · rcases le_total (h) (7/12) with _cut4|_cut4
        · rcases le_total (d) (1/6) with _cut5|_cut5
          · exact pay02x54 r p n c o g ee
              _cut1 _cut4
              (by linarith only [_cut2,_cut3]) _cut5
              (by linarith only [_cut1,_cut5]) _cut2
              _cut3 (by linarith only [_cut4,_cut5])
          · exact pay02x55 r p n c o g ee
              _cut1 _cut4
              _cut5 _dU
              (by linarith only [_dU,_cut1]) (by linarith only [_cut4,_cut5])
              _cut3 (by linarith only [_dU,_cut4])
        · rcases le_total (d) (1/6) with _cut5|_cut5
          · exact pay02x56 r p n c o g ee
              _cut4 (by linarith only [r.p_hmax])
              (by linarith only [_cut2,_cut3]) _cut5
              (by linarith only [_cut4,_cut5]) _cut2
              _cut3 (by linarith only [r.p_hmax,_cut5])
          · rcases le_total (h+d) (5/6) with _cut6|_cut6
            · exact pay02x57 r p n c o g ee
                _cut4 (by linarith only [r.p_hmax])
                _cut5 _dU
                (by linarith only [_dU,_cut4]) _cut2
                (by linarith only [_cut4,_cut5]) _cut6
            · exact pay02x58 r p n c o g ee
                _cut4 (by linarith only [r.p_hmax])
                _cut5 _dU
                (by linarith only [_dU,_cut4]) _cut2
                _cut6 (by linarith only [r.p_hmax,_dU])
    · exact pay02x59 r p n c o g ee
        _cut1 (by linarith only [r.p_hmax])
        _dL (by linarith only [r.p_hmax,_cut2])
        _cut2 (by linarith only [r.p_hmax,_dL])
        (by linarith only [_dL,_cut1]) (by linarith only [r.p_hmax,_cut2])

end Frankl.NearQuarter
