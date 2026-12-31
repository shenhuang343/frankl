module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and second interval, part 5
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay22x25
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 29/48 ≤ h) (_hu : h ≤ 59/96)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 11/48 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 47/48) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv78 := line78 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw107 := line107 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs78_107 : 0 ≤ s-(d+((1-2*(h-d))+(49/16-3*(h+d)))/2) := by
    linarith only [hs,valv78,valw107]
  have valw225 := line225 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs78_225 : 0 ≤ s-(d+((1-2*(h-d))+(129/32-4*(h+d)))/2) := by
    linarith only [hs,valv78,valw225]
  linarith only [xvu,
    mul_nonneg xvu xd1,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xs78_107,
    xs78_225,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_Nl,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay22x26
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 29/48 ≤ h) (_hu : h ≤ 59/96)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 11/48 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 47/48) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh216 := line216 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh216 := sub_nonneg.mpr valh216
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv78 := line78 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs78_122 : 0 ≤ s-(d+((1-2*(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv78,valw122]
  have valw107 := line107 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs78_107 : 0 ≤ s-(d+((1-2*(h-d))+(49/16-3*(h+d)))/2) := by
    linarith only [hs,valv78,valw107]
  have billh := _o.inner
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl xh216,
    xvu,
    mul_nonneg xvu xd1,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu _r.p_um,
    mul_nonneg xvu _r.p_zless,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl xh216,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu xs78_122,
    _r.p_N,
    _r.p_Nl,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs78_107,
    mul_nonneg _side xs78_107,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_ul xs78_107,
    mul_nonneg _r.p_um _ee,
    _r.failed,
    billh,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN,
    _g.useTwo _side,
    _r.gain _side,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay22x27
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 29/48 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 35/96 ≤ d) (_du : d ≤ 3/8)
    (_vl : 11/48 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 47/48 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwu := sub_nonneg.mpr _wu
  have valh389 := line389 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh389 := sub_nonneg.mpr valh389
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv78 := line78 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw255 := line255 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs78_255 : 0 ≤ s-(d+((1-2*(h-d))+(6-6*(h+d)))/2) := by
    linarith only [hs,valv78,valw255]
  linarith only [xvu,
    mul_nonneg xvu xd1,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xh389,
    xs78_255,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_Nl,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay22x28
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 29/48 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 35/96 ≤ d) (_du : d ≤ 3/8)
    (_vl : 11/48 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 47/48 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvu := sub_nonneg.mpr _vu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valh389 := line389 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh389 := sub_nonneg.mpr valh389
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv78 := line78 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw255 := line255 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs78_255 : 0 ≤ s-(d+((1-2*(h-d))+(6-6*(h+d)))/2) := by
    linarith only [hs,valv78,valw255]
  have billh := _o.inner
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl xvu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_ul,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_s1,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xwl xwu,
    mul_nonneg xwl _r.p_N,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xh389,
    mul_nonneg xwu _r.p_Nl,
    _r.p_Nl,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xh389,
    mul_nonneg _r.p_N _r.p_zless,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_ul xh389,
    mul_nonneg _r.p_ul xs78_255,
    mul_nonneg _r.p_zbase xh389,
    mul_nonneg _r.p_zbase xs78_255,
    _r.failed,
    billh,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.useTwo _side,
    billd,
    _r.lowN]

set_option maxHeartbeats 5000000 in
lemma pay22x29
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 29/48)
    (_dl : 3/8 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 5/24)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have valh127 := line127 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh127 := sub_nonneg.mpr valh127
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_122 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv26,valw122]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs3_122 : 0 ≤ s-(d+((1/2)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv3,valw122]
  linarith only [mul_nonneg xvu xvu,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xh127,
    xs26_122,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs26_122,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _side,
    mul_nonneg _r.p_s1 xs26_122,
    mul_nonneg _r.p_N xh127,
    mul_nonneg _r.p_Nl xh127,
    mul_nonneg _r.p_tl xh127,
    mul_nonneg _r.p_tv xs26_122,
    mul_nonneg _r.p_ul xh21,
    mul_nonneg _r.p_uv xh127,
    mul_nonneg _r.p_um xh127,
    mul_nonneg _r.p_um xs26_122,
    mul_nonneg _r.p_zless xh127,
    mul_nonneg xh21 xh21,
    mul_nonneg xh127 xs3_122,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay22x30
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 29/48)
    (_dl : 3/8 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 5/24)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvl := sub_nonneg.mpr _vl
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_122 : 0 ≤ s-(d+((1/2)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv3,valw122]
  have xvu := sub_nonneg.mpr _vu
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs26_122 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv26,valw122]
  have xwl := sub_nonneg.mpr _wl
  have valh127 := line127 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh127 := sub_nonneg.mpr valh127
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh216 := line216 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh216 := sub_nonneg.mpr valh216
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xvl xh21,
    mul_nonneg xvl xs3_122,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu xs26_122,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xh127,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    xs26_122,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg _r.p_d2 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs26_122,
    mul_nonneg _r.p_ml xs3_122,
    mul_nonneg _side xh21,
    mul_nonneg _r.p_tu _r.p_zless,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs26_122,
    mul_nonneg _r.p_ul xh127,
    mul_nonneg _r.p_ul xh216,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _r.p_um xs26_122,
    mul_nonneg xh127 xs26_122,
    _r.gain _side,
    billd,
    _r.raised,
    _r.lowN,
    _r.failed,
    mul_nonneg _ee _r.p_um,
    _g.useTwo _side]

end Frankl.NearQuarter
