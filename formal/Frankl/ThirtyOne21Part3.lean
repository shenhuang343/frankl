module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and first interval, part 3
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay21x13
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 5/16 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 13/16 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdl := sub_nonneg.mpr _dl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_15 : 0 ≤ s-(d+((2*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv6,valw15]
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  have billd := _c.inner
  unfold firstScale at billd
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl xh102,
    mul_nonneg xvl xs6_15,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    _ee,
    _p.p_sb,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg _r.p_d2 _r.p_Nl,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs3_15,
    mul_nonneg _r.p_N xs6_15,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _side xs6_15,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee xh102,
    mul_nonneg _ee xs6_15,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh102,
    mul_nonneg xh102 xs3_15,
    _r.high,
    reflect,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.gain _side,
    billd,
    _g.useTwo _side]

set_option maxHeartbeats 5000000 in
lemma pay21x14
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwu := sub_nonneg.mpr _wu
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_53 : 0 ≤ s-(d+((1/2)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv3,valw53]
  linarith only [xvu,
    mul_nonneg xvu xd1,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xh21,
    xs3_53,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_Nl,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay21x15
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_53 : 0 ≤ s-(d+((1/2)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv3,valw53]
  have billd := _c.inner
  unfold firstScale at billd
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    xvu,
    mul_nonneg xvu xd1,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu _r.p_um,
    mul_nonneg xvu _r.p_zless,
    mul_nonneg xwl xwu,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl xh21,
    mul_nonneg xwu _side,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu _p.p_sb,
    _r.p_N,
    _r.p_Nl,
    _ee,
    _p.p_sb,
    xs3_53,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xh21,
    mul_nonneg _r.p_ul xh21,
    mul_nonneg _r.p_uv xs3_53,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _r.p_um _p.p_sb,
    mul_nonneg _r.p_zless xs3_53,
    _r.failed,
    billd,
    _g.useTwo _side,
    _r.lowF,
    _r.gain _side,
    _g.useOne _side,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay21x16
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 43/48 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_10 : 0 ≤ s-(d+((2*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv6,valw10]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [mul_nonneg xdu xvl,
    mul_nonneg xvl xd0,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _ee,
    _p.p_sb,
    _side,
    xs6_10,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_Nl,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay21x17
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 43/48 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_10 : 0 ≤ s-(d+((2*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv6,valw10]
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  have billd := _c.inner
  unfold firstScale at billd
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [xhu,
    mul_nonneg xhu xd1,
    mul_nonneg xhu _r.p_zless,
    mul_nonneg xvl _r.p_ul,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwl xwu,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _side,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu _p.p_sb,
    _r.p_N,
    _r.p_Nl,
    _ee,
    _p.p_sb,
    xs6_10,
    mul_nonneg xd0 _p.p_sb,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xh21,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_ul xh21,
    mul_nonneg _r.p_uv xs6_10,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _r.p_um _p.p_sb,
    mul_nonneg _r.p_um xs6_10,
    _r.failed,
    billd,
    _g.useTwo _side,
    reflect,
    _r.gain _side,
    _g.useOne _side]

set_option maxHeartbeats 5000000 in
lemma pay21x18
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 5/16 ≤ d) (_du : d ≤ 1/3)
    (_vl : 7/24 ≤ h-d) (_vu : h-d ≤ 17/48)
    (_wl : 15/16 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv50 := line50 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs50_53 : 0 ≤ s-(d+(((h-d)+5/16)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv50,valw53]
  linarith only [xdu,
    _r.p_s1,
    _ee,
    _p.p_sb,
    xs50_53]

end Frankl.NearQuarter
