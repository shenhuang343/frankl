module

public import Frankl.ThirtyOne23Part1
public import Frankl.ThirtyOne23Part2
public import Frankl.ThirtyOne23Part3
public import Frankl.ThirtyOne23Part4
public import Frankl.ThirtyOne23Part5

/-!
# Large maximum and third interval
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 24000000 in
lemma block23
    (r : Sheet h d e s m l N t u W H J)
    (p : Last h d e s (m-1/64) t a H)
    (n : Numbers d s t a H ((s-d)/3))
    (c : Remainder h d s m t H ((s-d)/7))
    (o : d ≤ 1/8 → Numbers d s t a H d)
    (g : BigHead h d s m l t u W J)
    (ee : 0 ≤ (1/2-d)-e)
    (sbonus : 0 ≤ 3/4-s)
    (_dL : 5/16 ≤ d) (_dU : d ≤ 1/2) : False := by
  rcases le_total (h) (1/2) with _cut1|_cut1
  · rcases le_total (h+d) (5/6) with _cut2|_cut2
    · rcases le_total (h) (5/12) with _cut3|_cut3
      · rcases le_total (h+d) (3/4) with _cut4|_cut4
        · rcases le_total (h) (3/8) with _cut5|_cut5
          · rcases le_total (t) (-1/32) with _cut6|_cut6
            · exact pay23x1 r p n c o g ee sbonus (by linarith only [_cut6])
                (by linarith only [_dL,r.p_d2]) _cut5
                _dL (by linarith only [r.p_d2,_cut4])
                r.p_d2 (by linarith only [_dL,_cut5])
                (by linarith only [_dL,r.p_d2]) _cut4
            · exact pay23x2 r p n c o g ee sbonus (by linarith only [_cut6])
                (by linarith only [_dL,r.p_d2]) _cut5
                _dL (by linarith only [r.p_d2,_cut4])
                r.p_d2 (by linarith only [_dL,_cut5])
                (by linarith only [_dL,r.p_d2]) _cut4
          · rcases le_total (d) (1/3) with _cut6|_cut6
            · exact pay23x3 r p n c o g ee sbonus
                _cut5 _cut3
                _dL _cut6
                (by linarith only [_cut5,_cut6]) (by linarith only [_dL,_cut3])
                (by linarith only [_dL,_cut5]) _cut4
            · rcases le_total (h-d) (1/24) with _cut7|_cut7
              · rcases le_total (t) (-1/32) with _cut8|_cut8
                · exact pay23x4 r p n c o g ee sbonus (by linarith only [_cut8])
                    _cut5 (by linarith only [_cut4,_cut7])
                    _cut6 (by linarith only [r.p_d2,_cut4])
                    r.p_d2 _cut7
                    (by linarith only [_cut5,_cut6]) _cut4
                · exact pay23x5 r p n c o g ee sbonus (by linarith only [_cut8])
                    _cut5 (by linarith only [_cut4,_cut7])
                    _cut6 (by linarith only [r.p_d2,_cut4])
                    r.p_d2 _cut7
                    (by linarith only [_cut5,_cut6]) _cut4
              · exact pay23x6 r p n c o g ee sbonus
                  _cut5 _cut3
                  _cut6 (by linarith only [_cut4,_cut7])
                  _cut7 (by linarith only [_cut3,_cut6])
                  (by linarith only [_cut5,_cut6]) _cut4
        · rcases le_total (d) (3/8) with _cut5|_cut5
          · rcases le_total (h-d) (1/24) with _cut6|_cut6
            · exact pay23x7 r p n c o g ee sbonus
                (by linarith only [r.p_d2,_cut4]) _cut3
                (by linarith only [_cut4,_cut6]) _cut5
                r.p_d2 _cut6
                _cut4 (by linarith only [_cut3,_cut5])
            · exact pay23x8 r p n c o g ee sbonus
                (by linarith only [_cut4,_cut6]) _cut3
                (by linarith only [_cut3,_cut4]) _cut5
                _cut6 (by linarith only [_cut3,_cut4])
                _cut4 (by linarith only [_cut3,_cut5])
          · exact pay23x9 r p n c o g ee sbonus
              (by linarith only [r.p_d2,_cut4]) _cut3
              _cut5 (by linarith only [r.p_d2,_cut2])
              r.p_d2 (by linarith only [_cut3,_cut5])
              _cut4 _cut2
      · rcases le_total (h-d) (1/12) with _cut4|_cut4
        · exact pay23x10 r p n c o g ee sbonus
            _cut3 (by linarith only [_cut2,_cut4])
            (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d2,_cut2])
            r.p_d2 _cut4
            (by linarith only [_cut3,_cut4]) _cut2
        · exact pay23x11 r p n c o g ee sbonus
            _cut3 _cut1
            _dL (by linarith only [_cut2,_cut4])
            _cut4 (by linarith only [_dL,_cut1])
            (by linarith only [_dL,_cut3]) _cut2
    · rcases le_total (d) (5/12) with _cut3|_cut3
      · exact pay23x12 r p n c o g ee sbonus
          (by linarith only [r.p_d2,_cut2]) _cut1
          (by linarith only [_cut1,_cut2]) _cut3
          r.p_d2 (by linarith only [_cut1,_cut2])
          _cut2 (by linarith only [_cut1,_cut3])
      · rcases le_total (h+d) (11/12) with _cut4|_cut4
        · exact pay23x13 r p n c o g ee sbonus
            (by linarith only [r.p_d2,_cut2]) _cut1
            _cut3 (by linarith only [r.p_d2,_cut4])
            r.p_d2 (by linarith only [_cut1,_cut3])
            _cut2 _cut4
        · rcases le_total (t) (-1/32) with _cut5|_cut5
          · exact pay23x14 r p n c o g ee sbonus (by linarith only [_cut5])
              (by linarith only [r.p_d2,_cut4]) _cut1
              _cut3 _dU
              r.p_d2 (by linarith only [_cut1,_cut3])
              _cut4 (by linarith only [r.p_d3])
          · exact pay23x15 r p n c o g ee sbonus (by linarith only [_cut5])
              (by linarith only [r.p_d2,_cut4]) _cut1
              _cut3 _dU
              r.p_d2 (by linarith only [_cut1,_cut3])
              _cut4 (by linarith only [r.p_d3])
  · rcases le_total (h-d) (1/6) with _cut2|_cut2
    · rcases le_total (d) (5/12) with _cut3|_cut3
      · exact pay23x16 r p n c o g ee sbonus
          _cut1 (by linarith only [r.p_d3,_cut2])
          (by linarith only [_cut1,_cut2]) _cut3
          (by linarith only [_cut1,_cut3]) _cut2
          (by linarith only [_cut1,_cut2]) (by linarith only [r.p_d3])
      · rcases le_total (t) (-1/32) with _cut4|_cut4
        · exact pay23x17 r p n c o g ee sbonus (by linarith only [_cut4])
            _cut1 (by linarith only [r.p_d3,_cut2])
            _cut3 _dU
            r.p_d2 _cut2
            (by linarith only [_cut1,_cut3]) (by linarith only [r.p_d3])
        · exact pay23x18 r p n c o g ee sbonus (by linarith only [_cut4])
            _cut1 (by linarith only [r.p_d3,_cut2])
            _cut3 _dU
            r.p_d2 _cut2
            (by linarith only [_cut1,_cut3]) (by linarith only [r.p_d3])
    · rcases le_total (h) (7/12) with _cut3|_cut3
      · rcases le_total (h+d) (11/12) with _cut4|_cut4
        · exact pay23x19 r p n c o g ee sbonus
            _cut1 _cut3
            _dL (by linarith only [_cut2,_cut4])
            _cut2 (by linarith only [_dL,_cut3])
            (by linarith only [_dL,_cut1]) _cut4
        · exact pay23x20 r p n c o g ee sbonus
            (by linarith only [_cut2,_cut4]) _cut3
            (by linarith only [_cut3,_cut4]) (by linarith only [r.p_d3,_cut2])
            _cut2 (by linarith only [_cut3,_cut4])
            _cut4 (by linarith only [r.p_d3])
      · rcases le_total (h-d) (1/4) with _cut4|_cut4
        · rcases le_total (d) (3/8) with _cut5|_cut5
          · rcases le_total (h+d) (23/24) with _cut6|_cut6
            · exact pay23x21 r p n c o g ee sbonus
                _cut3 (by linarith only [_cut4,_cut6])
                (by linarith only [_cut3,_cut4]) _cut5
                (by linarith only [_cut3,_cut5]) _cut4
                (by linarith only [_cut3,_cut4]) _cut6
            · rcases le_total (t) (-1/32) with _cut7|_cut7
              · exact pay23x22 r p n c o g ee sbonus (by linarith only [_cut7])
                  _cut3 (by linarith only [r.p_d3,_cut4])
                  (by linarith only [_cut4,_cut6]) _cut5
                  (by linarith only [_cut3,_cut5]) _cut4
                  _cut6 (by linarith only [r.p_d3])
              · exact pay23x23 r p n c o g ee sbonus (by linarith only [_cut7])
                  _cut3 (by linarith only [r.p_d3,_cut4])
                  (by linarith only [_cut4,_cut6]) _cut5
                  (by linarith only [_cut3,_cut5]) _cut4
                  _cut6 (by linarith only [r.p_d3])
          · rcases le_total (t) (-1/32) with _cut6|_cut6
            · exact pay23x24 r p n c o g ee sbonus (by linarith only [_cut6])
                _cut3 (by linarith only [r.p_d3,_cut4])
                _cut5 (by linarith only [r.p_d3,_cut2])
                _cut2 _cut4
                (by linarith only [_cut3,_cut5]) (by linarith only [r.p_d3])
            · exact pay23x25 r p n c o g ee sbonus (by linarith only [_cut6])
                _cut3 (by linarith only [r.p_d3,_cut4])
                _cut5 (by linarith only [r.p_d3,_cut2])
                _cut2 _cut4
                (by linarith only [_cut3,_cut5]) (by linarith only [r.p_d3])
        · rcases le_total (h) (5/8) with _cut5|_cut5
          · rcases le_total (d) (1/3) with _cut6|_cut6
            · exact pay23x26 r p n c o g ee sbonus
                _cut3 _cut5
                _dL _cut6
                _cut4 (by linarith only [_dL,_cut5])
                (by linarith only [_dL,_cut3]) (by linarith only [_cut5,_cut6])
            · rcases le_total (t) (-1/32) with _cut7|_cut7
              · exact pay23x27 r p n c o g ee sbonus (by linarith only [_cut7])
                  _cut3 _cut5
                  _cut6 (by linarith only [r.p_d3,_cut4])
                  _cut4 (by linarith only [_cut5,_cut6])
                  (by linarith only [_cut3,_cut6]) (by linarith only [r.p_d3])
              · exact pay23x28 r p n c o g ee sbonus (by linarith only [_cut7])
                  _cut3 _cut5
                  _cut6 (by linarith only [r.p_d3,_cut4])
                  _cut4 (by linarith only [_cut5,_cut6])
                  (by linarith only [_cut3,_cut6]) (by linarith only [r.p_d3])
          · rcases le_total (t) (-1/32) with _cut6|_cut6
            · exact pay23x29 r p n c o g ee sbonus (by linarith only [_cut6])
                _cut5 (by linarith only [r.p_hmax])
                _dL (by linarith only [r.p_d3,_cut4])
                _cut4 (by linarith only [r.p_hmax,_dL])
                (by linarith only [_dL,_cut5]) (by linarith only [r.p_d3])
            · exact pay23x30 r p n c o g ee sbonus (by linarith only [_cut6])
                _cut5 (by linarith only [r.p_hmax])
                _dL (by linarith only [r.p_d3,_cut4])
                _cut4 (by linarith only [r.p_hmax,_dL])
                (by linarith only [_dL,_cut5]) (by linarith only [r.p_d3])

end Frankl.NearQuarter
