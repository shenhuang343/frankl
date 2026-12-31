module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and third interval, part 1
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay03x1
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 15/128 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 31/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdu := sub_nonneg.mpr _du
  have valh13 := line13 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh13 := sub_nonneg.mpr valh13
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  linarith only [mul_nonneg xhl _r.p_s1,
    xdu,
    mul_nonneg xdu _r.p_s0,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xdu xh13,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_zless,
    mul_nonneg xwu xs7_3,
    _r.p_l,
    _r.p_N,
    _ee,
    _p.p_ar,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xh13,
    mul_nonneg _r.p_N xh13,
    mul_nonneg _ee _g.p_s2,
    _r.high,
    _r.lowF,
    _r.failed,
    (_o (by linarith only [_du])).reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay03x2
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 7/128 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 47/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _p.p_sa,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _ee,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu _ee,
    mul_nonneg xwu _r.p_zless,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xh6,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_m xh6,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xh6,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.high,
    valy9,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay03x3
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 55/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw52 := line52 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_52 : 0 ≤ s-(d+((4*(h-d))+(3/2-2*(h+d)))/2) := by
    linarith only [hs,valv25,valw52]
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have billc := _c.outer
  linarith only [mul_nonneg xhu xs25_52,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvu xwu,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_m,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh6,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu _ee,
    mul_nonneg xwu xs25_52,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xh6,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l xs25_52,
    mul_nonneg _r.p_m xh6,
    mul_nonneg _r.p_m xs25_52,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_tl xs25_52,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xs25_52,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    billc,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay03x4
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/16 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdl := sub_nonneg.mpr _dl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw52 := line52 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_52 : 0 ≤ s-(d+((2*(h-d)+1/8)+(3/2-2*(h+d)))/2) := by
    linarith only [hs,valv22,valw52]
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xdl,
    mul_nonneg xdl xs22_52,
    mul_nonneg xdu xdu,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl xwu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _p.p_az,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xh6,
    mul_nonneg _r.p_R _p.p_sa,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy19,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x5
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/16 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw52 := line52 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_52 : 0 ≤ s-(d+((2*(h-d)+1/8)+(3/2-2*(h+d)))/2) := by
    linarith only [hs,valv22,valw52]
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have billd := _c.inner
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xdl,
    mul_nonneg xdl xvu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl xs22_52,
    mul_nonneg xdu _side,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _p.p_az,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xh6,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _side xs22_52,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy19,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x6
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 5/24)
    (_wl : 3/8 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw4 := line4 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_4 : 0 ≤ s-(d+((2*(h-d)+1/8)+(1-(h+d)))/2) := by
    linarith only [hs,valv26,valw4]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu xhu,
    mul_nonneg xhu xvu,
    mul_nonneg xhu _ee,
    mul_nonneg xdu _p.p_sa,
    mul_nonneg xdu xh6,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xwu xh6,
    mul_nonneg xwu xs26_4,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_m xh6,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xh6,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.high,
    valy9,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

end Frankl.NearQuarter
