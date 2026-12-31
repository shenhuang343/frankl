module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and second interval, part 2
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay22x7
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 19/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valh254 := line254 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh254 := sub_nonneg.mpr valh254
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_32 : 0 ≤ s-(d+((5*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv64,valw32]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [mul_nonneg xvl xvu,
    mul_nonneg xvl _side,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xh254,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu xh254,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    xs64_32,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs64_32,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs64_32,
    mul_nonneg _r.p_ml xh254,
    mul_nonneg _r.p_m xh254,
    mul_nonneg _r.p_N xh254,
    mul_nonneg _r.p_Nl xh254,
    mul_nonneg _side xh254,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs64_32,
    mul_nonneg _r.p_um _r.p_zless,
    mul_nonneg xs64_32 xs64_32,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay22x8
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_32 : 0 ≤ s-(d+((2*(h-d)+1/8)+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv22,valw32]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs25_32 : 0 ≤ s-(d+((4*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv25,valw32]
  have billc := _c.outer
  unfold nextScale at billc
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhu _p.p_sb,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_m,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _p.p_sb,
    mul_nonneg xwu xh9,
    _r.p_l,
    _r.p_N,
    xs22_32,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_32,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_N xs25_32,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs22_32,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tu xs25_32,
    mul_nonneg _r.p_tv xs25_32,
    mul_nonneg xs25_32 xs25_32,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay22x9
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 19/24) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw213 := line213 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_213 : 0 ≤ s-(d+((5*(h-d))+((h+d)-1/4))/2) := by
    linarith only [hs,valv64,valw213]
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy32 := line32 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvl xvl,
    mul_nonneg xvu _side,
    mul_nonneg xwl xd1,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tv,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs64_213,
    mul_nonneg xd0 _p.p_ar,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs64_213,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _side,
    mul_nonneg _r.p_s1 xs64_213,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_ml xs64_213,
    mul_nonneg _r.p_N xs64_213,
    mul_nonneg _r.p_Nl xs64_213,
    mul_nonneg _r.p_tl xh9,
    mul_nonneg xs64_213 xs64_213,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy32,
    hz,
    _r.lowJ]

set_option maxHeartbeats 5000000 in
lemma pay22x10
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 19/24) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw213 := line213 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_213 : 0 ≤ s-(d+((5*(h-d))+((h+d)-1/4))/2) := by
    linarith only [hs,valv64,valw213]
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [mul_nonneg xhu xh9,
    mul_nonneg xdu _side,
    mul_nonneg xvl _side,
    mul_nonneg xvl xs64_213,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xh9,
    mul_nonneg xwl xd1,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    xs64_213,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_N xs64_213,
    mul_nonneg _side xh9,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs64_213,
    mul_nonneg _r.p_um _r.p_zless,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay22x11
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 19/48 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 19/24) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw213 := line213 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_213 : 0 ≤ s-(d+((2*(h-d)+1/8)+((h+d)-1/4))/2) := by
    linarith only [hs,valv22,valw213]
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh69 := line69 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh69 := sub_nonneg.mpr valh69
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs25_213 : 0 ≤ s-(d+((4*(h-d))+((h+d)-1/4))/2) := by
    linarith only [hs,valv25,valw213]
  have billc := _c.outer
  unfold nextScale at billc
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhu _p.p_sb,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu xs22_213,
    xwl,
    mul_nonneg xwl xd1,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_Nu,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _p.p_sa,
    _r.p_l,
    _r.p_N,
    mul_nonneg xd1 _r.p_l,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_213,
    mul_nonneg _r.p_ml xh69,
    mul_nonneg _r.p_ml xs22_213,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs25_213,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs22_213,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tu xs25_213,
    mul_nonneg _r.p_tv xs25_213,
    mul_nonneg xs22_213 xs25_213,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay22x12
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 3/8 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_3 : 0 ≤ s-(d+((5*(h-d))+(1/2))/2) := by
    linarith only [hs,valv64,valw3]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billc := _c.outer
  unfold nextScale at billc
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhu xh9,
    mul_nonneg xdl xwl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl _p.p_sa,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu xh9,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    xs64_3,
    mul_nonneg xd1 _r.p_l,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 xs64_3,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs64_3,
    mul_nonneg _r.p_tl xh9,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tu xs64_3,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _ee xh9,
    mul_nonneg _p.p_sb xs64_3,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    reflect,
    _r.lowN]

end Frankl.NearQuarter
