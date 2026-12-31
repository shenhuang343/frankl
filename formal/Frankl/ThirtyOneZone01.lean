module

public import Frankl.ThirtyOne01Part1
public import Frankl.ThirtyOne01Part2
public import Frankl.ThirtyOne01Part3
public import Frankl.ThirtyOne01Part4
public import Frankl.ThirtyOne01Part5
public import Frankl.ThirtyOne01Part6

/-!
# Low maximum and first interval
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 24000000 in
lemma block01
    (r : Sheet h d e s m l N t u W H J)
    (p : First h d e s (m-1/64) t a b H)
    (n : Numbers d s t a H ((s-d)/1))
    (c : Remainder h d s m t H (firstScale d e s))
    (o : Remainder h d s m t H (s-d))
    (g : SmallHead h d e s m t W H)
    (ee : 0 ≤ d-e)
    (_dL : 0 ≤ d) (_dU : d ≤ 1/4) : False := by
  rcases le_total (h) (1/2) with _cut1|_cut1
  · rcases le_total (h+d) (1/2) with _cut2|_cut2
    · rcases le_total (h-d) (1/4) with _cut3|_cut3
      · rcases le_total (d) (1/8) with _cut4|_cut4
        · exact pay01x1 r p n c o g ee
            r.hbase (by linarith only [_cut2,_cut3])
            _dL _cut4
            (by linarith only [r.hbase,_cut4]) _cut3
            (by linarith only [r.hbase,_dL]) _cut2
        · rcases le_total (h-d) (1/8) with _cut5|_cut5
          · rcases le_total (d) (3/16) with _cut6|_cut6
            · exact pay01x2 r p n c o g ee
                r.hbase (by linarith only [_cut2,_cut5])
                _cut4 _cut6
                (by linarith only [r.hbase,_cut6]) _cut5
                (by linarith only [r.hbase,_cut4]) _cut2
            · rcases le_total (h-d) (1/16) with _cut7|_cut7
              · rcases le_total (d) (7/32) with _cut8|_cut8
                · rcases le_total (h) (1/4) with _cut9|_cut9
                  · exact pay01x3 r p n c o g ee
                      r.hbase _cut9
                      _cut6 _cut8
                      (by linarith only [r.hbase,_cut8]) _cut7
                      (by linarith only [r.hbase,_cut6]) (by linarith only [_cut8,_cut9])
                  · rcases le_total (h+d) (15/32) with _cut10|_cut10
                    · exact pay01x4 r p n c o g ee
                        _cut9 (by linarith only [_cut7,_cut10])
                        _cut6 _cut8
                        (by linarith only [_cut8,_cut9]) _cut7
                        (by linarith only [_cut6,_cut9]) _cut10
                    · exact pay01x5 r p n c o g ee
                        _cut9 (by linarith only [_cut2,_cut7])
                        (by linarith only [_cut7,_cut10]) _cut8
                        (by linarith only [_cut8,_cut9]) _cut7
                        _cut10 _cut2
                · rcases le_total (t) (-1/32) with _cut9|_cut9
                  · exact pay01x6 r p n c o g ee (by linarith only [_cut9])
                      r.hbase (by linarith only [_cut2,_cut7])
                      _cut8 _dU
                      r.p_d2 _cut7
                      (by linarith only [r.hbase,_cut8]) _cut2
                  · exact pay01x7 r p n c o g ee (by linarith only [_cut9])
                      r.hbase (by linarith only [_cut2,_cut7])
                      _cut8 _dU
                      r.p_d2 _cut7
                      (by linarith only [r.hbase,_cut8]) _cut2
              · rcases le_total (h) (9/32) with _cut8|_cut8
                · rcases le_total (h+d) (15/32) with _cut9|_cut9
                  · exact pay01x8 r p n c o g ee
                      (by linarith only [_cut6,_cut7]) _cut8
                      _cut6 (by linarith only [_cut7,_cut9])
                      _cut7 (by linarith only [_cut6,_cut8])
                      (by linarith only [_cut6,_cut7]) _cut9
                  · exact pay01x9 r p n c o g ee
                      (by linarith only [_cut7,_cut9]) _cut8
                      _cut6 (by linarith only [_cut2,_cut7])
                      _cut7 (by linarith only [_cut6,_cut8])
                      _cut9 _cut2
                · exact pay01x10 r p n c o g ee
                    _cut8 (by linarith only [_cut2,_cut5])
                    _cut6 (by linarith only [_cut2,_cut7])
                    _cut7 _cut5
                    (by linarith only [_cut6,_cut8]) _cut2
          · exact pay01x11 r p n c o g ee
              (by linarith only [_cut4,_cut5]) (by linarith only [_cut2,_cut3])
              _cut4 (by linarith only [_cut2,_cut5])
              _cut5 _cut3
              (by linarith only [_cut4,_cut5]) _cut2
      · exact pay01x12 r p n c o g ee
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
                  · exact pay01x13 r p n c o g ee (by linarith only [_cut9])
                      (by linarith only [_dU,_cut2]) _cut7
                      (by linarith only [_cut2,_cut8]) _dU
                      r.p_d2 _cut8
                      _cut2 (by linarith only [_dU,_cut7])
                  · exact pay01x14 r p n c o g ee (by linarith only [_cut9])
                      (by linarith only [_dU,_cut2]) _cut7
                      (by linarith only [_cut2,_cut8]) _dU
                      r.p_d2 _cut8
                      _cut2 (by linarith only [_dU,_cut7])
                · rcases le_total (d) (11/48) with _cut9|_cut9
                  · rcases le_total (h-d) (1/16) with _cut10|_cut10
                    · exact pay01x15 r p n c o g ee
                        (by linarith only [_cut2,_cut8]) _cut7
                        (by linarith only [_cut2,_cut10]) _cut9
                        _cut8 _cut10
                        _cut2 (by linarith only [_cut7,_cut9])
                    · rcases le_total (d) (7/32) with _cut11|_cut11
                      · exact pay01x16 r p n c o g ee
                          (by linarith only [_cut2,_cut10]) _cut7
                          (by linarith only [_cut2,_cut7]) _cut11
                          _cut10 (by linarith only [_cut2,_cut7])
                          _cut2 (by linarith only [_cut7,_cut11])
                      · exact pay01x17 r p n c o g ee
                          (by linarith only [_cut2,_cut10]) _cut7
                          _cut11 _cut9
                          _cut10 (by linarith only [_cut7,_cut11])
                          _cut2 (by linarith only [_cut7,_cut9])
                  · rcases le_total (t) (-1/32) with _cut10|_cut10
                    · exact pay01x18 r p n c o g ee (by linarith only [_cut10])
                        (by linarith only [_cut2,_cut8]) _cut7
                        _cut9 _dU
                        _cut8 (by linarith only [_cut7,_cut9])
                        _cut2 (by linarith only [_dU,_cut7])
                    · exact pay01x19 r p n c o g ee (by linarith only [_cut10])
                        (by linarith only [_cut2,_cut8]) _cut7
                        _cut9 _dU
                        _cut8 (by linarith only [_cut7,_cut9])
                        _cut2 (by linarith only [_dU,_cut7])
              · rcases le_total (h-d) (1/12) with _cut8|_cut8
                · rcases le_total (h) (5/16) with _cut9|_cut9
                  · rcases le_total (d) (11/48) with _cut10|_cut10
                    · rcases le_total (h+d) (25/48) with _cut11|_cut11
                      · rcases le_total (d) (7/32) with _cut12|_cut12
                        · exact pay01x20 r p n c o g ee
                            _cut7 (by linarith only [_cut8,_cut11])
                            (by linarith only [_cut2,_cut8]) _cut12
                            (by linarith only [_cut7,_cut12]) _cut8
                            _cut2 _cut11
                        · exact pay01x21 r p n c o g ee
                            _cut7 (by linarith only [_cut8,_cut11])
                            _cut12 _cut10
                            (by linarith only [_cut7,_cut10]) _cut8
                            (by linarith only [_cut7,_cut12]) _cut11
                      · exact pay01x22 r p n c o g ee
                          _cut7 _cut9
                          (by linarith only [_cut8,_cut11]) _cut10
                          (by linarith only [_cut7,_cut10]) _cut8
                          _cut11 (by linarith only [_cut8,_cut10])
                    · exact pay01x23 r p n c o g ee
                        _cut7 _cut9
                        _cut10 _dU
                        (by linarith only [_dU,_cut7]) _cut8
                        (by linarith only [_cut7,_cut10]) (by linarith only [_dU,_cut9])
                  · exact pay01x24 r p n c o g ee
                      _cut9 _cut6
                      (by linarith only [_cut8,_cut9]) _dU
                      (by linarith only [_dU,_cut9]) _cut8
                      (by linarith only [_cut8,_cut9]) (by linarith only [_dU,_cut6])
                · rcases le_total (d) (7/32) with _cut9|_cut9
                  · rcases le_total (h) (5/16) with _cut10|_cut10
                    · exact pay01x25 r p n c o g ee
                        _cut7 _cut10
                        (by linarith only [_cut2,_cut5]) _cut9
                        _cut8 _cut5
                        _cut2 (by linarith only [_cut9,_cut10])
                    · exact pay01x26 r p n c o g ee
                        _cut10 _cut6
                        (by linarith only [_cut2,_cut5]) _cut9
                        (by linarith only [_cut9,_cut10]) _cut5
                        _cut2 (by linarith only [_cut6,_cut9])
                  · exact pay01x27 r p n c o g ee
                      (by linarith only [_cut8,_cut9]) _cut6
                      _cut9 _dU
                      _cut8 (by linarith only [_cut6,_cut9])
                      (by linarith only [_cut8,_cut9]) (by linarith only [_dU,_cut6])
            · exact pay01x28 r p n c o g ee
                _cut6 _cut4
                (by linarith only [_cut5,_cut6]) _dU
                (by linarith only [_dU,_cut6]) _cut5
                (by linarith only [_cut5,_cut6]) (by linarith only [_dU,_cut4])
          · exact pay01x29 r p n c o g ee
              (by linarith only [_cut2,_cut5]) _cut4
              (by linarith only [_cut2,_cut3]) _dU
              _cut5 _cut3
              _cut2 (by linarith only [_dU,_cut4])
        · rcases le_total (h+d) (5/8) with _cut5|_cut5
          · exact pay01x30 r p n c o g ee
              _cut4 (by linarith only [_cut3,_cut5])
              (by linarith only [_cut2,_cut3]) _dU
              (by linarith only [_dU,_cut4]) _cut3
              _cut2 _cut5
          · exact pay01x31 r p n c o g ee
              _cut4 _cut1
              (by linarith only [_cut3,_cut5]) _dU
              (by linarith only [_dU,_cut4]) _cut3
              _cut5 (by linarith only [_dU,_cut1])
      · exact pay01x32 r p n c o g ee
          (by linarith only [_cut2,_cut3]) _cut1
          _dL _dU
          _cut3 (by linarith only [_dL,_cut1])
          _cut2 (by linarith only [_dU,_cut1])
  · rcases le_total (h-d) (1/2) with _cut2|_cut2
    · rcases le_total (h+d) (2/3) with _cut3|_cut3
      · exact pay01x33 r p n c o g ee
          _cut1 (by linarith only [_cut2,_cut3])
          _dL (by linarith only [_cut1,_cut3])
          (by linarith only [_cut1,_cut3]) _cut2
          (by linarith only [_dL,_cut1]) _cut3
      · rcases le_total (h) (7/12) with _cut4|_cut4
        · exact pay01x34 r p n c o g ee
            _cut1 _cut4
            (by linarith only [_cut2,_cut3]) _dU
            (by linarith only [_dU,_cut1]) _cut2
            _cut3 (by linarith only [_dU,_cut4])
        · exact pay01x35 r p n c o g ee
            _cut4 (by linarith only [r.p_hmax])
            (by linarith only [_cut2,_cut3]) _dU
            (by linarith only [_dU,_cut4]) _cut2
            _cut3 (by linarith only [r.p_hmax,_dU])
    · exact pay01x36 r p n c o g ee
        _cut1 (by linarith only [r.p_hmax])
        _dL (by linarith only [r.p_hmax,_cut2])
        _cut2 (by linarith only [r.p_hmax,_dL])
        (by linarith only [_dL,_cut1]) (by linarith only [r.p_hmax,_cut2])

end Frankl.NearQuarter
