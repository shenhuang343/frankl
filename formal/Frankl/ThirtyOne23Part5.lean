module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and third interval, part 5
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay23x25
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
    (_dl : 3/8 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwu := sub_nonneg.mpr _wu
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_122 : 0 ≤ s-(d+((1/2)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv3,valw122]
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billd := _c.inner
  linarith only [mul_nonneg xhl xwu,
    mul_nonneg xhl xh21,
    mul_nonneg xdl xvu,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvu xs3_122,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _ee,
    mul_nonneg xwu _sbonus,
    _r.p_N,
    _r.p_Nl,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg _r.p_d2 _r.p_Nl,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_ml xh21,
    mul_nonneg _r.p_N _sbonus,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv xs3_122,
    mul_nonneg _r.p_ul xs3_122,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um _p.p_sa,
    mul_nonneg _sbonus xh21,
    _r.high,
    _r.lowN,
    _r.gain _side,
    billd,
    _r.raised,
    _r.failed,
    _g.useTwo _side,
    _g.useOne _side]

set_option maxHeartbeats 5000000 in
lemma pay23x26
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 5/16 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 43/48 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw195 := line195 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_195 : 0 ≤ s-(d+((2*(h-d))+(49/16-3*(h+d)))/2) := by
    linarith only [hs,valv6,valw195]
  have xwl := sub_nonneg.mpr _wl
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_45 : 0 ≤ s-(d+((2*(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv6,valw45]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billd := _c.inner
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdu xwu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu xs6_195,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwu xwu,
    _r.p_N,
    _r.p_Nl,
    _r.p_um,
    xs6_45,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_zless,
    mul_nonneg _r.p_ml xs6_45,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv _sbonus,
    mul_nonneg _r.p_tv xs6_195,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um _p.p_sa,
    _r.floor,
    _r.failed,
    billd,
    _r.raised,
    _r.lowF,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay23x27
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
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_53 : 0 ≤ s-(d+((3*(h-d)-1/4)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv11,valw53]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [xvl,
    mul_nonneg xvl _r.p_s0,
    mul_nonneg xvl _r.p_ul,
    mul_nonneg xwl xwu,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu _sbonus,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xs11_53,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs11_53,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs11_53,
    mul_nonneg _r.p_uv _r.p_zless,
    _r.high,
    _r.lowF,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay23x28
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
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwu := sub_nonneg.mpr _wu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_53 : 0 ≤ s-(d+((3*(h-d)-1/4)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv11,valw53]
  have billd := _c.inner
  linarith only [mul_nonneg xhl xwu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdu _side,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_s0,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _r.p_R,
    mul_nonneg xvl _side,
    mul_nonneg xvl _r.p_ul,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _sbonus,
    _r.p_N,
    _r.p_Nl,
    mul_nonneg xd0 _p.p_sa,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs11_53,
    mul_nonneg _r.p_N _r.p_zless,
    mul_nonneg _r.p_N _sbonus,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tu xs11_53,
    mul_nonneg _r.p_tv _sbonus,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_uv xs11_53,
    mul_nonneg _r.p_um _p.p_sa,
    _r.high,
    _r.lowF,
    _r.lowN,
    _r.failed,
    billd,
    _r.raised,
    _r.gain _side,
    _g.useTwo _side]

set_option maxHeartbeats 5000000 in
lemma pay23x29
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ -t-1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 17/48)
    (_wl : 15/16 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_53 : 0 ≤ s-(d+(((h-d)+1/4)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv9,valw53]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [mul_nonneg xdl xvu,
    mul_nonneg xvl xvl,
    mul_nonneg xvu xvu,
    mul_nonneg xwl xh1,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sa,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xs9_53,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs9_53,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs9_53,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _sbonus xh1,
    _r.high,
    _r.lowF,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay23x30
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ t+1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 17/48)
    (_wl : 15/16 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwu := sub_nonneg.mpr _wu
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xwl := sub_nonneg.mpr _wl
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_53 : 0 ≤ s-(d+(((h-d)+1/4)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv9,valw53]
  have billd := _c.inner
  linarith only [mul_nonneg xhl xwu,
    xhl,
    mul_nonneg xhl xh1,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _side,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _side,
    _r.p_N,
    _r.p_Nl,
    mul_nonneg xd0 _p.p_sa,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xh1,
    mul_nonneg _r.p_N _sbonus,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _r.p_um _p.p_sa,
    mul_nonneg _r.p_um xs9_53,
    _r.high,
    _r.lowN,
    _r.failed,
    billd,
    _g.useTwo _side,
    _r.lowF,
    _r.raised,
    _r.gain _side]

end Frankl.NearQuarter
