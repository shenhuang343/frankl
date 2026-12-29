module

public import Frankl.FourthLines

/-!
# Intermediate maximum and third interval
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell13x1
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  linarith only [mul_nonneg xdu xwu,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _r.p_Nl,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xdu xh1,
    mul_nonneg xvl _p.p_ar,
    mul_nonneg xvu _r.p_N,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_s1 _p.p_az,
    mul_nonneg _r.p_ml _p.p_ar,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _r.p_R,
    mul_nonneg _r.p_m _r.p_R,
    mul_nonneg _r.p_m _r.p_tv,
    mul_nonneg _r.p_R _r.p_N,
    mul_nonneg _r.p_R _p.p_ar,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_Nu _p.p_ar,
    mul_nonneg _r.p_Nl _p.p_sa,
    mul_nonneg _r.p_Nl _p.p_az,
    mul_nonneg _r.p_tl _r.p_tu,
    mul_nonneg _r.p_tv _r.p_tv,
    mul_nonneg _r.p_tv _p.p_sa,
    mul_nonneg _p.p_sa xh1,
    mul_nonneg _p.p_a _p.p_ar,
    mul_nonneg _p.p_az _p.p_az,
    mul_nonneg _p.p_ar _s2,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 10000000 in
lemma zone13
    (r : Data h d (1/2-d) s m l N t u W H J)
    (p : Last h d (1/2-d) s m t a H)
    (s2 : 0 ≤ s-2*d)
    (dL : 1/4 ≤ d) (dU : d ≤ 1/3) : False := by
  exact cell13x1 r p s2
    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU])
    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU])
    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU])
    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,dL,dU])

end Frankl.QuarterFC
