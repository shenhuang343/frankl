module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and third interval, part 3
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay23x13
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/12 ≤ d) (_du : d ≤ 11/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdl := sub_nonneg.mpr _dl
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_10 : 0 ≤ s-(d+((4*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv25,valw10]
  have xwu := sub_nonneg.mpr _wu
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_17 : 0 ≤ s-(d+((4*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv25,valw17]
  have billc := _c.outer
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl xh52,
    mul_nonneg xvl _r.p_Nl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwl xs25_10,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    _r.p_um,
    xs25_17,
    mul_nonneg _r.p_d3 xs25_17,
    mul_nonneg _r.p_s0 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh52,
    mul_nonneg _r.p_z xs25_17,
    mul_nonneg _r.p_Nl xh52,
    mul_nonneg _r.p_Nl xs25_17,
    mul_nonneg _r.p_tl xh52,
    mul_nonneg _r.p_tl xs25_17,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv xs25_10,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_uv xs25_10,
    mul_nonneg _r.p_um _p.p_sa,
    mul_nonneg _r.p_um xh52,
    mul_nonneg _r.p_um xs25_10,
    mul_nonneg _sbonus xh52,
    mul_nonneg xs25_10 xs25_10,
    _r.failed,
    billc,
    _r.raised,
    _r.lowN]

set_option maxHeartbeats 5000000 in
lemma pay23x14
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ -t-1/32)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xwu := sub_nonneg.mpr _wu
  have valh31 := line31 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh31 := sub_nonneg.mpr valh31
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_53 : 0 ≤ s-(d+((4*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv25,valw53]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu xh31,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _side,
    xh31,
    xs25_53,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs25_53,
    mul_nonneg _r.p_s0 _r.p_s0,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 xh31,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs25_53,
    mul_nonneg _r.p_N xs25_53,
    mul_nonneg _r.p_tv xs25_53,
    mul_nonneg _side _sbonus,
    mul_nonneg xs25_53 xs25_53,
    _r.floor,
    _r.failed,
    _r.capR,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay23x15
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ t+1/32)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_53 : 0 ≤ s-(d+((4*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv25,valw53]
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh31 := line31 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh31 := sub_nonneg.mpr valh31
  linarith only [mul_nonneg xhu xvu,
    mul_nonneg xhu _r.p_l,
    mul_nonneg xhu _side,
    mul_nonneg xhu _p.p_sa,
    mul_nonneg xvl _p.p_a,
    mul_nonneg xvl _p.p_ar,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu _r.p_e,
    mul_nonneg xvu xs25_53,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _p.p_sa,
    _r.p_N,
    mul_nonneg _r.p_hmin _r.p_N,
    mul_nonneg xd1 xs25_53,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 xs25_53,
    mul_nonneg _r.p_ml _r.p_tu,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xh31,
    mul_nonneg _r.p_ml xs25_53,
    mul_nonneg _r.p_l _r.p_tu,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_R xs25_53,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_N _r.p_e,
    mul_nonneg _r.p_Nu xs25_53,
    mul_nonneg _r.p_Nl _r.p_e,
    mul_nonneg _side _r.p_e,
    mul_nonneg _r.p_tu _p.p_a,
    mul_nonneg _r.p_tu _p.p_az,
    mul_nonneg _r.p_tu _p.p_ar,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _r.p_uv _p.p_a,
    mul_nonneg _r.p_uv _p.p_az,
    mul_nonneg _r.p_uv _p.p_ar,
    mul_nonneg _p.p_sa _p.p_ar,
    mul_nonneg _ee _p.p_a,
    mul_nonneg _p.p_a xs25_53,
    _r.high,
    _r.lowN,
    _r.bonusFloor _side,
    _r.gainAlt _side,
    _p.regular,
    _r.raised]

set_option maxHeartbeats 5000000 in
lemma pay23x16
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs22_10 : 0 ≤ s-(d+((2*(h-d)+1/8)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv22,valw10]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs7_10 : 0 ≤ s-(d+(((h-d)+1/4)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv7,valw10]
  have billd := _c.inner
  linarith only [mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu xh102,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_uv,
    xs2_10,
    xs22_10,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 xs2_10,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _r.p_s1 xs7_10,
    mul_nonneg _r.p_ml xs2_10,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tu xs2_10,
    mul_nonneg _r.p_tv _sbonus,
    mul_nonneg _r.p_tv xs2_10,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um _p.p_sa,
    mul_nonneg xh102 xs7_10,
    _r.failed,
    billd,
    _r.raised,
    _r.lowN,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay23x17
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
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
  have billc := _c.outer
  linarith only [xhl,
    mul_nonneg xvl _r.p_ul,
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
    mul_nonneg _r.p_s1 xs2_53,
    mul_nonneg _r.p_m xh102,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_N xs2_53,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um xs2_53,
    mul_nonneg _side _sbonus,
    mul_nonneg xh102 xs2_53,
    _r.floor,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN,
    _r.capR,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay23x18
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_53 : 0 ≤ s-(d+((3*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv2,valw53]
  have xwl := sub_nonneg.mpr _wl
  have billd := _c.inner
  linarith only [mul_nonneg xhl _r.p_ml,
    mul_nonneg xhl _r.p_tv,
    mul_nonneg xhl _r.p_e,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl xh102,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu xs2_53,
    mul_nonneg xwl xh102,
    xs2_53,
    mul_nonneg _r.p_s0 _r.p_um,
    mul_nonneg _r.p_s1 xs2_53,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs2_53,
    mul_nonneg _r.p_l _r.p_tu,
    mul_nonneg _r.p_N _side,
    mul_nonneg _r.p_N _r.p_tu,
    mul_nonneg _r.p_N _r.p_tv,
    mul_nonneg _r.p_N _sbonus,
    mul_nonneg _r.p_Nu xs2_53,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _side _r.p_uv,
    mul_nonneg _side xs2_53,
    mul_nonneg _r.p_tu _r.p_um,
    mul_nonneg _r.p_tu _p.p_a,
    mul_nonneg _r.p_tu _p.p_az,
    mul_nonneg _r.p_tu _p.p_ar,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _r.p_uv _p.p_a,
    mul_nonneg _r.p_uv _p.p_ar,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um _r.p_e,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg _p.p_sa _ee,
    mul_nonneg _r.p_e _ee,
    mul_nonneg _p.p_a xs2_53,
    mul_nonneg _p.p_ar xs2_53,
    _r.high,
    _r.lowN,
    _r.bonusFloor _side,
    _r.gain _side,
    billd,
    _r.raised]

end Frankl.NearQuarter
