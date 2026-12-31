module

public import Frankl.ThirtyOne12Part1
public import Frankl.ThirtyOne12Part2
public import Frankl.ThirtyOne12Part3

/-!
# Intermediate maximum and second interval
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 24000000 in
lemma block12
    (r : Sheet h d e s m l N t u W H J)
    (p : Next h d e s (m-1/64) t a b H)
    (n : Numbers d s t a H ((s-d)/2))
    (c : Remainder h d s m t H (nextScale d e s))
    (o : Remainder h d s m t H ((s-d)/3))
    (g : SmallHead h d e s m t W H)
    (ee : 0 ≤ (1/2-d)-e)
    (_dL : 1/4 ≤ d) (_dU : d ≤ 5/16) : False := by
  rcases le_total (h) (1/2) with _cut1|_cut1
  · rcases le_total (h) (3/8) with _cut2|_cut2
    · rcases le_total (h) (1/3) with _cut3|_cut3
      · rcases le_total (h) (7/24) with _cut4|_cut4
        · rcases le_total (t) (-1/32) with _cut5|_cut5
          · exact pay12x1 r p n c o g ee (by linarith only [_cut5])
              (by linarith only [_dL,r.p_d2]) _cut4
              _dL (by linarith only [r.p_d2,_cut4])
              r.p_d2 (by linarith only [_dL,_cut4])
              (by linarith only [_dL,r.p_d2]) (by linarith only [r.p_d2,_cut4])
          · exact pay12x2 r p n c o g ee (by linarith only [_cut5])
              (by linarith only [_dL,r.p_d2]) _cut4
              _dL (by linarith only [r.p_d2,_cut4])
              r.p_d2 (by linarith only [_dL,_cut4])
              (by linarith only [_dL,r.p_d2]) (by linarith only [r.p_d2,_cut4])
        · rcases le_total (t) (-1/32) with _cut5|_cut5
          · exact pay12x3 r p n c o g ee (by linarith only [_cut5])
              _cut4 _cut3
              _dL _dU
              r.p_d2 (by linarith only [_dL,_cut3])
              (by linarith only [_dL,_cut4]) (by linarith only [_dU,_cut3])
          · exact pay12x4 r p n c o g ee (by linarith only [_cut5])
              _cut4 _cut3
              _dL _dU
              r.p_d2 (by linarith only [_dL,_cut3])
              (by linarith only [_dL,_cut4]) (by linarith only [_dU,_cut3])
      · rcases le_total (h+d) (5/8) with _cut4|_cut4
        · exact pay12x5 r p n c o g ee
            _cut3 _cut2
            _dL (by linarith only [_cut3,_cut4])
            (by linarith only [_cut3,_cut4]) (by linarith only [_dL,_cut2])
            (by linarith only [_dL,_cut3]) _cut4
        · rcases le_total (h-d) (1/12) with _cut5|_cut5
          · exact pay12x6 r p n c o g ee
              _cut3 _cut2
              (by linarith only [_cut4,_cut5]) _dU
              (by linarith only [_dU,_cut3]) _cut5
              _cut4 (by linarith only [_dU,_cut2])
          · exact pay12x7 r p n c o g ee
              (by linarith only [_cut4,_cut5]) _cut2
              _dL (by linarith only [_cut2,_cut5])
              _cut5 (by linarith only [_dL,_cut2])
              _cut4 (by linarith only [_cut2,_cut5])
    · rcases le_total (h) (7/16) with _cut3|_cut3
      · rcases le_total (t) (-1/32) with _cut4|_cut4
        · exact pay12x8 r p n c o g ee (by linarith only [_cut4])
            _cut2 _cut3
            _dL _dU
            (by linarith only [_dU,_cut2]) (by linarith only [_dL,_cut3])
            (by linarith only [_dL,_cut2]) (by linarith only [_dU,_cut3])
        · exact pay12x9 r p n c o g ee (by linarith only [_cut4])
            _cut2 _cut3
            _dL _dU
            (by linarith only [_dU,_cut2]) (by linarith only [_dL,_cut3])
            (by linarith only [_dL,_cut2]) (by linarith only [_dU,_cut3])
      · rcases le_total (h+d) (3/4) with _cut4|_cut4
        · rcases le_total (h-d) (3/16) with _cut5|_cut5
          · exact pay12x10 r p n c o g ee
              _cut3 (by linarith only [_cut4,_cut5])
              _dL _dU
              (by linarith only [_dU,_cut3]) _cut5
              (by linarith only [_dL,_cut3]) _cut4
          · exact pay12x11 r p n c o g ee
              _cut3 _cut1
              _dL (by linarith only [_cut4,_cut5])
              _cut5 (by linarith only [_dL,_cut1])
              (by linarith only [_dL,_cut3]) _cut4
        · rcases le_total (h-d) (3/16) with _cut5|_cut5
          · exact pay12x12 r p n c o g ee
              _cut3 _cut1
              (by linarith only [_cut4,_cut5]) _dU
              (by linarith only [_dU,_cut3]) _cut5
              _cut4 (by linarith only [_dU,_cut1])
          · exact pay12x13 r p n c o g ee
              (by linarith only [_cut4,_cut5]) _cut1
              _dL _dU
              _cut5 (by linarith only [_dL,_cut1])
              _cut4 (by linarith only [_dU,_cut1])
  · rcases le_total (h) (7/12) with _cut2|_cut2
    · exact pay12x14 r p n c o g ee
        _cut1 _cut2
        _dL _dU
        (by linarith only [_dU,_cut1]) (by linarith only [_dL,_cut2])
        (by linarith only [_dL,_cut1]) (by linarith only [_dU,_cut2])
    · rcases le_total (h-d) (1/3) with _cut3|_cut3
      · exact pay12x15 r p n c o g ee
          _cut2 (by linarith only [_dU,_cut3])
          _dL _dU
          (by linarith only [_dU,_cut2]) _cut3
          (by linarith only [_dL,_cut2]) (by linarith only [_dU,_cut3])
      · exact pay12x16 r p n c o g ee
          _cut2 (by linarith only [r.p_hmax])
          _dL _dU
          _cut3 (by linarith only [r.p_hmax,_dL])
          (by linarith only [_dL,_cut2]) (by linarith only [r.p_hmax,_dU])

end Frankl.NearQuarter
