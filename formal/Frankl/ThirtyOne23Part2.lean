module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and third interval, part 2
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay23x7
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 19/24) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvu := sub_nonneg.mpr _vu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw213 := line213 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_213 : 0 ≤ s-(d+((5*(h-d))+((h+d)-1/4))/2) := by
    linarith only [hs,valv64,valw213]
  have billc := _c.outer
  linarith only [mul_nonneg xhl xvu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_m,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvl _p.p_ar,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xh9,
    mul_nonneg xwl xd1,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl _sbonus,
    _r.p_l,
    _r.p_N,
    mul_nonneg xd0 _r.p_m,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sa,
    mul_nonneg _r.p_d3 _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_N xs64_213,
    mul_nonneg _r.p_tl xh9,
    mul_nonneg _r.p_tl xs64_213,
    mul_nonneg _r.p_um _r.p_zless,
    mul_nonneg _sbonus xs64_213,
    _r.high,
    _r.lowN,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay23x8
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 19/48 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 19/24) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw213 := line213 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_213 : 0 ≤ s-(d+((2*(h-d)+1/8)+((h+d)-1/4))/2) := by
    linarith only [hs,valv22,valw213]
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs25_213 : 0 ≤ s-(d+((4*(h-d))+((h+d)-1/4))/2) := by
    linarith only [hs,valv25,valw213]
  have billc := _c.outer
  have billd := _c.inner
  linarith only [mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _sbonus,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    xwl,
    mul_nonneg xwl xd1,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_Nu,
    mul_nonneg xwl _r.p_tv,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_213,
    mul_nonneg _r.p_ml xs22_213,
    mul_nonneg _r.p_N xs25_213,
    mul_nonneg _r.p_tl xs22_213,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tu xs25_213,
    mul_nonneg _r.p_tv xs25_213,
    mul_nonneg xs22_213 xs25_213,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay23x9
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 3/8 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvu := sub_nonneg.mpr _vu
  have xhu := sub_nonneg.mpr _hu
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_3 : 0 ≤ s-(d+((5*(h-d))+(1/2))/2) := by
    linarith only [hs,valv64,valw3]
  have billc := _c.outer
  linarith only [mul_nonneg xhl xvu,
    mul_nonneg xhu _r.p_tu,
    mul_nonneg xhu xh9,
    xdl,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xh9,
    mul_nonneg xwl _sbonus,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sa,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_R xs64_3,
    mul_nonneg _r.p_N xs64_3,
    mul_nonneg _r.p_tl xh9,
    mul_nonneg _r.p_tl xs64_3,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um _p.p_sa,
    mul_nonneg _r.p_um _r.p_zless,
    mul_nonneg _r.p_zless xs64_3,
    mul_nonneg _sbonus xh9,
    _r.high,
    _r.lowN,
    _r.failed,
    billc,
    _r.raised]

set_option maxHeartbeats 5000000 in
lemma pay23x10
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_3 : 0 ≤ s-(d+((4*(h-d))+(1/2))/2) := by
    linarith only [hs,valv25,valw3]
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have billc := _c.outer
  have billd := _c.inner
  linarith only [mul_nonneg xhl xd1,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xhl _sbonus,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xwl xwl,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    _r.p_um,
    xs25_3,
    mul_nonneg xd0 _p.p_ar,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_l,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs25_3,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_3,
    mul_nonneg _r.p_ml xh52,
    mul_nonneg _r.p_m xh52,
    mul_nonneg _r.p_N xs25_3,
    mul_nonneg _r.p_Nl xs25_3,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um _p.p_sa,
    mul_nonneg _r.p_um xh52,
    mul_nonneg _r.p_um xs25_3,
    mul_nonneg xs25_3 xs25_3,
    _r.failed,
    billc,
    _r.raised,
    _r.lowN,
    billd,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay23x11
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 35/48 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv7,valw15]
  have valv38 := line38 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs38_3 : 0 ≤ s-(d+((2*(h-d)+1/8)+(1/2))/2) := by
    linarith only [hs,valv38,valw3]
  have billd := _c.inner
  linarith only [mul_nonneg xdl xd1,
    mul_nonneg xdl _r.p_Nl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xs7_3,
    xs7_15,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d2 _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs38_3,
    mul_nonneg _r.p_ml xs7_3,
    mul_nonneg _r.p_N xs38_3,
    mul_nonneg _r.p_Nl xs38_3,
    mul_nonneg _r.p_tl xs7_3,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _p.p_ar xs7_3,
    mul_nonneg xs38_3 xs38_3,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay23x12
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_17 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw17]
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_45 : 0 ≤ s-(d+((3*(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv2,valw45]
  have billd := _c.inner
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy3 := line3 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xdu _r.p_z,
    mul_nonneg xdu _r.p_Nl,
    mul_nonneg xdu xs2_17,
    _r.p_l,
    _r.p_N,
    xs2_10,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg _r.p_s0 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _r.p_m xs2_17,
    mul_nonneg _r.p_z xs2_17,
    mul_nonneg _r.p_Nl xs2_17,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tu xs2_10,
    mul_nonneg _r.p_tv xs2_10,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um xh52,
    mul_nonneg _r.p_um xs2_17,
    mul_nonneg _r.p_um xs2_45,
    mul_nonneg _sbonus xs2_10,
    mul_nonneg xs2_17 xs2_17,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy3,
    hz,
    _r.lowN]

end Frankl.NearQuarter
