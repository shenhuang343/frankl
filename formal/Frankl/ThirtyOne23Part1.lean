module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and third interval, part 1
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay23x1
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ -t-1/32)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwu := sub_nonneg.mpr _wu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_21 : 0 ≤ s-(d+((4*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv25,valw21]
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [mul_nonneg xhu xwu,
    mul_nonneg xwl xwl,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    _r.p_m,
    _r.p_N,
    _side,
    xs25_21,
    mul_nonneg xd0 _p.p_sa,
    mul_nonneg xd0 _p.p_ar,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs25_21,
    mul_nonneg _r.p_d3 _r.p_ml,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_21,
    mul_nonneg _r.p_ml xs25_21,
    mul_nonneg _r.p_N xs25_21,
    mul_nonneg _r.p_Nl xs25_21,
    mul_nonneg _side _sbonus,
    mul_nonneg xs25_21 xs25_21,
    _r.high,
    _r.lowF,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay23x2
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ t+1/32)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwu := sub_nonneg.mpr _wu
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_21 : 0 ≤ s-(d+((4*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv25,valw21]
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billc := _c.outer
  linarith only [mul_nonneg xhu xwu,
    mul_nonneg xhu _r.p_s0,
    mul_nonneg xhu xh19,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xh19,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _side,
    _r.p_l,
    _r.p_N,
    xs25_21,
    mul_nonneg xd0 _p.p_ar,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs25_21,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh19,
    mul_nonneg _r.p_N xs25_21,
    mul_nonneg _side xh19,
    mul_nonneg _r.p_tv xs25_21,
    mul_nonneg _r.p_um _r.p_zless,
    mul_nonneg _r.p_zless xs25_21,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay23x3
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 5/16 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 5/48)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv94 := line94 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs94_15 : 0 ≤ s-(d+((3*(h-d)+1/16)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv94,valw15]
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have billd := _c.inner
  linarith only [mul_nonneg xhl xhl,
    mul_nonneg xhu _r.p_Nl,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl xvl,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    xs94_15,
    mul_nonneg xd0 _p.p_ar,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs94_15,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_Nl xs94_15,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv _sbonus,
    mul_nonneg xh9 xs94_15,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay23x4
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ -t-1/32)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 19/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_32 : 0 ≤ s-(d+((5*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv64,valw32]
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh254 := line254 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh254 := sub_nonneg.mpr valh254
  linarith only [mul_nonneg xvl _p.p_sa,
    mul_nonneg xvl _sbonus,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_ul,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    _side,
    xs64_32,
    mul_nonneg xd0 _p.p_ar,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs64_32,
    mul_nonneg _r.p_d3 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xh254,
    mul_nonneg _r.p_s1 xs64_32,
    mul_nonneg _r.p_ml xh254,
    mul_nonneg _r.p_N xh254,
    mul_nonneg _r.p_N xs64_32,
    mul_nonneg _r.p_Nl xh254,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um xs64_32,
    mul_nonneg _side _sbonus,
    mul_nonneg _sbonus xh254,
    mul_nonneg xs64_32 xs64_32,
    _r.high,
    _r.lowF,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay23x5
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_side : 0 ≤ t+1/32)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 19/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh254 := line254 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh254 := sub_nonneg.mpr valh254
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_32 : 0 ≤ s-(d+((5*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv64,valw32]
  have billc := _c.outer
  linarith only [mul_nonneg xhu xh254,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _side,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh254,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_tu,
    mul_nonneg xwu _r.p_ul,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    mul_nonneg xd0 _p.p_sa,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs64_32,
    mul_nonneg _r.p_m xh254,
    mul_nonneg _r.p_N xh254,
    mul_nonneg _r.p_N xs64_32,
    mul_nonneg _side xh254,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_uv xs64_32,
    mul_nonneg _r.p_um _r.p_zless,
    mul_nonneg _r.p_um xs64_32,
    mul_nonneg _sbonus xs64_32,
    mul_nonneg xs64_32 xs64_32,
    _r.high,
    _r.lowF,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay23x6
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_32 : 0 ≤ s-(d+((2*(h-d)+1/8)+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv22,valw32]
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs25_32 : 0 ≤ s-(d+((4*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv25,valw32]
  have billc := _c.outer
  have billd := _c.inner
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu xh9,
    _r.p_l,
    _r.p_N,
    _r.p_um,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_32,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_m xh9,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_Nl xs22_32,
    mul_nonneg _r.p_tl xs22_32,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tu xs25_32,
    mul_nonneg _r.p_tv xs25_32,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_uv xs25_32,
    mul_nonneg _r.p_um _r.p_zless,
    mul_nonneg xs25_32 xs25_32,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd]

end Frankl.NearQuarter
