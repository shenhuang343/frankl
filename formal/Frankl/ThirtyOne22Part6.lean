module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and second interval, part 6
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay22x31
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 3/8 ≤ d) (_du : d ≤ 19/48)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwu := sub_nonneg.mpr _wu
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_122 : 0 ≤ s-(d+((3/4-(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv117,valw122]
  linarith only [xvu,
    mul_nonneg xvu xd1,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xh21,
    xs117_122,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_Nl,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay22x32
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 3/8 ≤ d) (_du : d ≤ 19/48)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwu := sub_nonneg.mpr _wu
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_122 : 0 ≤ s-(d+((3/4-(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv117,valw122]
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billh := _o.inner
  have billd := _c.inner
  unfold nextScale at billd
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xhl xwu,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl xwu,
    mul_nonneg xvl xh21,
    mul_nonneg xvl xs117_122,
    mul_nonneg xwl _r.p_N,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _ee,
    mul_nonneg xwu _p.p_sb,
    mul_nonneg xwu _r.p_zbase,
    _r.p_Nl,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg _r.p_d2 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_N _ee,
    mul_nonneg _r.p_N _r.p_zless,
    mul_nonneg _r.p_Nl _r.p_e,
    mul_nonneg _side xs117_122,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _ee xh21,
    mul_nonneg _p.p_sb xs117_122,
    mul_nonneg _r.p_zbase xs117_122,
    mul_nonneg xs117_122 xs117_122,
    _r.failed,
    billh,
    _g.useTwo _side,
    _r.lowF,
    billd,
    reflect,
    _r.raised,
    _r.lowN,
    _r.gain _side]

set_option maxHeartbeats 5000000 in
lemma pay22x33
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 5/16 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 43/48 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  have xvl := sub_nonneg.mpr _vl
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
  unfold nextScale at billd
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdu xwu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvu xs6_195,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_uv,
    _r.p_N,
    _r.p_Nl,
    _r.p_um,
    xs6_45,
    mul_nonneg xd1 _r.p_Nl,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs6_195,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_ml xs6_45,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs6_45,
    mul_nonneg _r.p_tu xs6_195,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_uv _p.p_sa,
    _r.floor,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay22x34
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_45 : 0 ≤ s-(d+((3*(h-d)-1/4)+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv11,valw45]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_53 : 0 ≤ s-(d+((3*(h-d)-1/4)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv11,valw53]
  have billd := _c.inner
  unfold nextScale at billd
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu xwu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu xh21,
    _r.p_N,
    _r.p_Nl,
    _r.p_um,
    xs11_45,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs11_45,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_N xs11_45,
    mul_nonneg _r.p_N xs11_53,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs11_45,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs11_45,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_uv _p.p_sa,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _r.p_uv xs11_53,
    mul_nonneg _r.p_um _p.p_sb,
    mul_nonneg _r.p_um _r.p_zless,
    mul_nonneg xs11_45 xs11_45,
    _r.failed,
    billd,
    _r.raised,
    reflect,
    _r.lowN]

set_option maxHeartbeats 5000000 in
lemma pay22x35
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 29/48 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 47/48) : False := by
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw107 := line107 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_107 : 0 ≤ s-(d+((3*(h-d)-1/4)+(49/16-3*(h+d)))/2) := by
    linarith only [hs,valv11,valw107]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_122 : 0 ≤ s-(d+((3*(h-d)-1/4)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv11,valw122]
  have valh389 := line389 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh389 := sub_nonneg.mpr valh389
  have billd := _c.inner
  unfold nextScale at billd
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xdu xwu,
    mul_nonneg xdu _r.p_s0,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu _p.p_sb,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    _r.p_N,
    _r.p_Nl,
    _r.p_um,
    xs11_107,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_um,
    mul_nonneg _r.p_s0 xs11_107,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs11_122,
    mul_nonneg _r.p_ml xs11_107,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tl xs11_107,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs11_122,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _r.p_um xh389,
    mul_nonneg _r.p_um xs11_122,
    mul_nonneg _p.p_sa xs11_107,
    mul_nonneg _p.p_sb xs11_122,
    mul_nonneg xs11_122 xs11_122,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    _r.lowN]

set_option maxHeartbeats 5000000 in
lemma pay22x36
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 29/48 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 35/96)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 47/48) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv79 := line79 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw107 := line107 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_107 : 0 ≤ s-(d+((4*(h-d)-1/2)+(49/16-3*(h+d)))/2) := by
    linarith only [hs,valv79,valw107]
  have valw225 := line225 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_225 : 0 ≤ s-(d+((4*(h-d)-1/2)+(129/32-4*(h+d)))/2) := by
    linarith only [hs,valv79,valw225]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh389 := line389 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh389 := sub_nonneg.mpr valh389
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_122 : 0 ≤ s-(d+((4*(h-d)-1/2)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv79,valw122]
  linarith only [xvl,
    mul_nonneg xvl _r.p_Nu,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu _r.p_m,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xs79_107,
    xs79_225,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s0 xh389,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs79_122,
    mul_nonneg _r.p_Nl xs79_107,
    mul_nonneg _r.p_zless xs79_107,
    mul_nonneg xh389 xh389,
    mul_nonneg xs79_107 xs79_122,
    _r.floor]

end Frankl.NearQuarter
