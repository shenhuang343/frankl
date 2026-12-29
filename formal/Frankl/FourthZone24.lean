module

public import Frankl.FourthLines

/-!
# Large maximum and fourth interval
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell24x1
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ s-3/4)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/3 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have j0 := _g.slice
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdu _p.p_ar,
    mul_nonneg xdu _sbonus,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _p.p_ar,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _p.p_az,
    mul_nonneg xwu _sbonus,
    _r.p_N,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_s1 _sbonus,
    mul_nonneg _r.p_ml _sbonus,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_tl _sbonus,
    mul_nonneg _r.p_tv _p.p_sa,
    mul_nonneg _r.p_uv _p.p_sa,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg _p.p_ar xh1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0,
    _r.lowG]

set_option maxHeartbeats 10000000 in
lemma zone24
    (r : Data h d (1/2-d) s m l N t u W H J)
    (p : Last h d (1/2-d) s m t a H)
    (g : Large h d s m l t u W H J ((s-d)/7))
    (sbonus : 0 ≤ s-3/4)
    (_dL : 1/3 ≤ d) (_dU : d ≤ 1/2) : False := by
  exact cell24x1 r p g sbonus
    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU])
    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU])
    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU])
    (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU]) (by linarith only [r.p_hmin,r.p_hmax,r.p_d2,r.p_d3,_dL,_dU])

end Frankl.QuarterFC
