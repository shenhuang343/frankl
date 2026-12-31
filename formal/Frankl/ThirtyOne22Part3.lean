module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and second interval, part 3
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay22x13
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_3 : 0 ≤ s-(d+((4*(h-d))+(1/2))/2) := by
    linarith only [hs,valv25,valw3]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [xhl,
    mul_nonneg xhl xd1,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl _r.p_l,
    mul_nonneg xvl _r.p_m,
    mul_nonneg xvl _r.p_um,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwl xwl,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _ee,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu _r.p_m,
    _r.p_N,
    _r.p_um,
    xs25_3,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 xs25_3,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_3,
    mul_nonneg _r.p_ml xs25_3,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs25_3,
    mul_nonneg _r.p_N xs25_3,
    mul_nonneg _r.p_tl xs25_3,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee xh52,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs25_3,
    mul_nonneg xs25_3 xs25_3,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN,
    billc]

set_option maxHeartbeats 5000000 in
lemma pay22x14
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 35/48 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv38 := line38 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs38_3 : 0 ≤ s-(d+((2*(h-d)+1/8)+(1/2))/2) := by
    linarith only [hs,valv38,valw3]
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs38_15 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv38,valw15]
  have xwu := sub_nonneg.mpr _wu
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xs7_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv7,valw15]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl xvl,
    mul_nonneg xvu xs38_3,
    mul_nonneg xvu xs38_15,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _r.p_um,
    xs7_3,
    mul_nonneg xd1 _r.p_l,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs7_15,
    mul_nonneg _r.p_s1 xs38_15,
    mul_nonneg _r.p_ml xs7_3,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs7_15,
    mul_nonneg _r.p_N xs38_3,
    mul_nonneg _r.p_Nl xs38_3,
    mul_nonneg _r.p_tl xs7_3,
    mul_nonneg _r.p_tl xs7_15,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tu xs38_3,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xs7_15,
    mul_nonneg _ee xh52,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs7_3,
    mul_nonneg _p.p_sb xs38_3,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay22x15
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_17 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw17]
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have xwu := sub_nonneg.mpr _wu
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_45 : 0 ≤ s-(d+((3*(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv2,valw45]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xdu _r.p_Nl,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu xs2_17,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xs2_10,
    mul_nonneg xwu xs2_17,
    _r.p_l,
    _r.p_N,
    _ee,
    mul_nonneg _r.p_s0 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _r.p_ml xs2_10,
    mul_nonneg _r.p_ml xs2_45,
    mul_nonneg _r.p_z _p.p_sb,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs2_17,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs2_10,
    mul_nonneg _r.p_tl xs2_45,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_um xh52,
    mul_nonneg _r.p_um xs2_17,
    mul_nonneg _r.p_zbase xs2_10,
    mul_nonneg xs2_17 xs2_17,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN]

set_option maxHeartbeats 5000000 in
lemma pay22x16
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_10 : 0 ≤ s-(d+((4*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv25,valw10]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  linarith only [mul_nonneg xvu _r.p_Nl,
    mul_nonneg xwl _r.p_ml,
    mul_nonneg xwl _r.p_m,
    mul_nonneg xwl _p.p_sb,
    mul_nonneg xwu _r.p_N,
    _r.p_l,
    _r.p_N,
    _r.p_uv,
    _ee,
    _side,
    xs25_10,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs25_10,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _side,
    mul_nonneg _r.p_s1 xh52,
    mul_nonneg _r.p_s1 xs25_10,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xh52,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xh52,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _side _r.p_zless,
    mul_nonneg xs25_10 xs25_10,
    _r.high,
    _r.lowN,
    _r.floor,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay22x17
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdl := sub_nonneg.mpr _dl
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_10 : 0 ≤ s-(d+((4*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv25,valw10]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billc := _c.outer
  unfold nextScale at billc
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl xh52,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xh52,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu xs25_10,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs25_10,
    mul_nonneg xd1 _p.p_sb,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 xs25_10,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs25_10,
    mul_nonneg _r.p_ml xh52,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xh52,
    mul_nonneg _side xs25_10,
    mul_nonneg _r.p_ul _p.p_sb,
    mul_nonneg _r.p_um xs25_10,
    mul_nonneg _p.p_sb _r.p_zless,
    mul_nonneg _r.p_zbase xs25_10,
    _r.high,
    _r.lowN,
    _r.gain _side,
    billc,
    _r.raised,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay22x18
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_10 : 0 ≤ s-(d+(((h-d)+1/4)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv7,valw10]
  have xwl := sub_nonneg.mpr _wl
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs22_10 : 0 ≤ s-(d+((2*(h-d)+1/8)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv22,valw10]
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl _r.p_tv,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu _r.p_um,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xs7_10,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xs2_10,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _ee,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 xs2_10,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _r.p_ml xs2_10,
    mul_nonneg _r.p_z _p.p_sb,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_N xs2_10,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs2_10,
    mul_nonneg _r.p_tl xs22_10,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_um xs2_10,
    mul_nonneg _r.p_um xs7_10,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _r.p_zbase xs2_10,
    mul_nonneg xh102 xs7_10,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN,
    billd]

end Frankl.NearQuarter
