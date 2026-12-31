module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and third interval, part 4
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay23x19
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 13/16 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_17 : 0 ≤ s-(d+((1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv3,valw17]
  have valw89 := line89 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_89 : 0 ≤ s-(d+((1/2)+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw89]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs6_17 : 0 ≤ s-(d+((2*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv6,valw17]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have billd := _c.inner
  linarith only [mul_nonneg xdl xvu,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl xwu,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu xs3_17,
    mul_nonneg xwu xs3_89,
    _r.p_N,
    _r.p_Nl,
    _p.p_ar,
    mul_nonneg xd1 _r.p_Nl,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs6_17,
    mul_nonneg _r.p_d3 _p.p_ar,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_89,
    mul_nonneg _r.p_ml xs3_17,
    mul_nonneg _r.p_ml xs6_17,
    mul_nonneg _r.p_l _sbonus,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_N xs3_17,
    mul_nonneg _r.p_tl xs3_17,
    mul_nonneg _r.p_tv _sbonus,
    mul_nonneg _p.p_ar xs3_17,
    mul_nonneg _r.p_zless xs6_17,
    mul_nonneg xh102 xs3_89,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay23x20
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 13/24 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_53 : 0 ≤ s-(d+((1/2)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv3,valw53]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh40 := line40 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh40 := sub_nonneg.mpr valh40
  have valh111 := line111 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh111 := sub_nonneg.mpr valh111
  have billd := _c.inner
  linarith only [xhu,
    mul_nonneg xhu _r.p_ul,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu xvl,
    mul_nonneg xvl xwu,
    mul_nonneg xvl xh102,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    xs3_53,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_53,
    mul_nonneg _r.p_ml xs3_53,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um xh40,
    mul_nonneg _r.p_um xh111,
    mul_nonneg xh102 xh102,
    _r.floor,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN]

set_option maxHeartbeats 5000000 in
lemma pay23x21
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 29/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_53 : 0 ≤ s-(d+((3/4-(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv117,valw53]
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_45 : 0 ≤ s-(d+((3/4-(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv117,valw45]
  have valh127 := line127 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh127 := sub_nonneg.mpr valh127
  have billd := _c.inner
  linarith only [mul_nonneg xdl _r.p_tv,
    xvu,
    mul_nonneg xvu xd1,
    mul_nonneg xvu xs117_53,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu xs117_45,
    _r.p_N,
    _r.p_Nl,
    _r.p_um,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs117_45,
    mul_nonneg _r.p_ml xs117_45,
    mul_nonneg _r.p_N xh127,
    mul_nonneg _r.p_Nl xh127,
    mul_nonneg _r.p_tl xs117_45,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um _p.p_sa,
    mul_nonneg _r.p_um xh127,
    mul_nonneg xh127 xs117_45,
    _r.failed,
    billd,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay23x22
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_122 : 0 ≤ s-(d+((3/4-(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv117,valw122]
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy32 := line32 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvu xd1,
    mul_nonneg xvu _r.p_zless,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu _sbonus,
    mul_nonneg xwu xs117_122,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xs117_122,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs117_122,
    mul_nonneg _sbonus xh21,
    _r.high,
    valy32,
    hz,
    _r.lowJ,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay23x23
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_122 : 0 ≤ s-(d+((3/4-(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv117,valw122]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  have billd := _c.inner
  linarith only [mul_nonneg xhu _sbonus,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_ul,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu _sbonus,
    mul_nonneg xwu xs117_122,
    _r.p_N,
    _r.p_Nl,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_N _r.p_zless,
    mul_nonneg _r.p_N _sbonus,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv _sbonus,
    mul_nonneg _r.p_ul xs117_122,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um _p.p_sa,
    mul_nonneg _sbonus xh21,
    _r.high,
    _r.lowN,
    _r.failed,
    billd,
    _r.raised,
    _r.gain _side,
    _g.useTwo _side]

set_option maxHeartbeats 5000000 in
lemma pay23x24
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 3/8 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_122 : 0 ≤ s-(d+((1/2)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv3,valw122]
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  linarith only [xdl,
    mul_nonneg xvu xd1,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu _sbonus,
    mul_nonneg xwu xs3_122,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xs3_122,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_122,
    mul_nonneg _sbonus xh21,
    _r.high,
    _r.lowF,
    _r.lowJ,
    _r.floor]

end Frankl.NearQuarter
