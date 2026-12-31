module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and second interval, part 4
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay22x19
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_53 : 0 ≤ s-(d+((3*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv2,valw53]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  linarith only [xhl,
    mul_nonneg xvl _r.p_s0,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _side,
    xs2_53,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs2_53,
    mul_nonneg _r.p_s0 _r.p_s0,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs2_53,
    mul_nonneg _r.p_m xh102,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_N xs2_53,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_uv _r.p_zless,
    mul_nonneg _r.p_um xs2_53,
    mul_nonneg xh102 xs2_53,
    _r.floor,
    _r.failed,
    _r.capR,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay22x20
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdl := sub_nonneg.mpr _dl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_53 : 0 ≤ s-(d+((3*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv2,valw53]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billc := _c.outer
  unfold nextScale at billc
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdl xh102,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xwl _p.p_sb,
    mul_nonneg xwl xh102,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_tu,
    _r.p_uv,
    _ee,
    xs2_53,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _p.p_sb,
    mul_nonneg xd1 xs2_53,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs2_53,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xh102,
    mul_nonneg _r.p_tu _r.p_zless,
    mul_nonneg _r.p_tv xs2_53,
    mul_nonneg _r.p_ul _p.p_sb,
    mul_nonneg _r.p_uv _r.p_zless,
    mul_nonneg _ee xh102,
    _r.high,
    _r.lowN,
    _r.bonusFloor _side,
    _r.gain _side,
    billc,
    _r.raised,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay22x21
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 13/16 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_17 : 0 ≤ s-(d+((2*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv6,valw17]
  have xwu := sub_nonneg.mpr _wu
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs3_17 : 0 ≤ s-(d+((1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv3,valw17]
  have valw89 := line89 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_89 : 0 ≤ s-(d+((1/2)+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw89]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xwl xs6_17,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu xs3_17,
    mul_nonneg xwu xs3_89,
    _r.p_N,
    _r.p_Nl,
    _r.p_um,
    mul_nonneg xd1 _r.p_Nl,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs6_17,
    mul_nonneg _r.p_d3 xs3_17,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_89,
    mul_nonneg _r.p_ml xs3_17,
    mul_nonneg _r.p_ml xs6_17,
    mul_nonneg _r.p_m xs6_17,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_N xs3_17,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs3_17,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xs6_17,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs3_17,
    mul_nonneg _r.p_zless xs6_17,
    mul_nonneg xh102 xs3_89,
    _r.floor,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay22x22
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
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
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [xhu,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_Nl,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_um,
    mul_nonneg xvl xh102,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    xs3_53,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg _r.p_d2 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs3_53,
    mul_nonneg _r.p_ml xs3_53,
    mul_nonneg _r.p_R xs3_53,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_tl xs3_53,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_um xh102,
    mul_nonneg xh102 xh102,
    mul_nonneg xh102 xs3_53,
    _r.floor,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN]

set_option maxHeartbeats 5000000 in
lemma pay22x23
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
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
  unfold nextScale at billd
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xvu xd1,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _p.p_sa,
    mul_nonneg xvu _r.p_zless,
    mul_nonneg xvu xs117_53,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_z,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu xs117_45,
    _r.p_N,
    _r.p_Nl,
    _r.p_um,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_ml xs117_45,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_N xs117_53,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xh127,
    mul_nonneg _r.p_tl xs117_45,
    mul_nonneg _r.p_tu _p.p_sa,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs117_53,
    mul_nonneg _r.p_uv _p.p_sa,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _r.p_um xh127,
    _r.failed,
    billd,
    _r.raised,
    _r.lowF,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay22x24
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 29/48)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 47/48) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw107 := line107 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_107 : 0 ≤ s-(d+((3/4-(h-d))+(49/16-3*(h+d)))/2) := by
    linarith only [hs,valv117,valw107]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_122 : 0 ≤ s-(d+((3/4-(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv117,valw122]
  have valh127 := line127 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh127 := sub_nonneg.mpr valh127
  have billd := _c.inner
  unfold nextScale at billd
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [xhu,
    mul_nonneg xhu _p.p_sa,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _p.p_sb,
    mul_nonneg xvu xvu,
    mul_nonneg xwl xwl,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu xs117_107,
    _r.p_N,
    _r.p_um,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs117_122,
    mul_nonneg _r.p_d2 _r.p_Nl,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs117_122,
    mul_nonneg _r.p_ml xs117_107,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_N xh127,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tl xs117_107,
    mul_nonneg _r.p_tu _p.p_sa,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs117_122,
    mul_nonneg _r.p_uv _p.p_sa,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _p.p_sa xs117_122,
    mul_nonneg _p.p_sb xs117_107,
    _r.failed,
    billd,
    _r.raised,
    reflect,
    mul_nonneg _ee _r.p_um,
    _r.lowN]

end Frankl.NearQuarter
