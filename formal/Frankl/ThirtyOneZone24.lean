module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and fourth interval
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay24x1
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ s-3/4)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 5/16 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 17/48)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have billd := _c.inner
  linarith only [mul_nonneg xdl xdl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl _sbonus,
    mul_nonneg xdu _p.p_ar,
    mul_nonneg xvl xvl,
    mul_nonneg xvu _r.p_um,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _p.p_ar,
    _r.p_N,
    _r.p_um,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _sbonus,
    mul_nonneg _r.p_ml _p.p_az,
    mul_nonneg _r.p_ml _sbonus,
    mul_nonneg _r.p_l _p.p_ar,
    mul_nonneg _r.p_l _r.p_zbase,
    mul_nonneg _r.p_m _r.p_uv,
    mul_nonneg _r.p_R _r.p_um,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_tl _sbonus,
    mul_nonneg _p.p_a _p.p_ar,
    mul_nonneg _p.p_az _p.p_az,
    mul_nonneg _p.p_ar _r.p_zbase,
    mul_nonneg _p.p_ar _sbonus,
    mul_nonneg _p.p_ar xh1,
    mul_nonneg _r.p_zbase _sbonus,
    mul_nonneg _sbonus _sbonus,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced,
    _r.lowN]

set_option maxHeartbeats 24000000 in
lemma block24
    (r : Sheet h d e s m l N t u W H J)
    (p : Last h d e s (m-1/64) t a H)
    (n : Numbers d s t a H ((s-d)/3))
    (c : Remainder h d s m t H ((s-d)/7))
    (o : d ≤ 1/8 → Numbers d s t a H d)
    (g : BigHead h d s m l t u W J)
    (ee : 0 ≤ (1/2-d)-e)
    (sbonus : 0 ≤ s-3/4)
    (_dL : 5/16 ≤ d) (_dU : d ≤ 1/2) : False := by
  exact pay24x1 r p n c o g ee sbonus
    (by linarith only [_dL,r.p_d2]) (by linarith only [r.p_hmax])
    _dL _dU
    r.p_d2 (by linarith only [r.p_hmax,_dL])
    (by linarith only [_dL,r.p_d2]) (by linarith only [r.p_d3])

end Frankl.NearQuarter
