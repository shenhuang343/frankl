module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and third interval, part 2
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay03x7
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/24 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb3 : 0 ≤ s-d-((1/2)+(5/8))/2 := by
    linarith only [hs,valv3,mid]
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valw31 := line31 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_31 : 0 ≤ s-(d+((1/2)+(2-3*(h+d)))/2) := by
    linarith only [hs,valv3,valw31]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xvu,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu xb3,
    mul_nonneg xvl xb3,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu xs3_31,
    _r.p_l,
    _r.p_N,
    _ee,
    _p.p_ar,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xs3_31,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.high,
    valy6,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay03x8
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/4 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  linarith only [mul_nonneg xdu _r.p_s0,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_Nu,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_N,
    xwu,
    mul_nonneg xwu _r.p_s0,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _g.p_s2,
    mul_nonneg xwu _r.p_zless,
    _r.p_l,
    _r.p_N,
    _ee,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _ee _g.p_s2,
    _r.high,
    _r.lowF,
    _r.failed,
    (_o (by linarith only [_du])).reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay03x9
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_71 : 0 ≤ s-(d+((4*(h-d))+(3*(h+d)-1))/2) := by
    linarith only [hs,valv25,valw71]
  have xdu := sub_nonneg.mpr _du
  have xwl := sub_nonneg.mpr _wl
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have billc := _c.outer
  linarith only [mul_nonneg xhu xvu,
    mul_nonneg xhu _r.p_tv,
    mul_nonneg xhu xs25_71,
    mul_nonneg xdu xwl,
    mul_nonneg xvl xwl,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl _ee,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu xh11,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_d3 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs25_71,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_m xh11,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_tl xs25_71,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xh11,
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
lemma pay03x10
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_102 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv22,valw102]
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs25_102 : 0 ≤ s-(d+((4*(h-d))+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv25,valw102]
  have xwu := sub_nonneg.mpr _wu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have billc := _c.outer
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy52 := line52 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu xh19,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_m,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xs22_102,
    mul_nonneg xvu xs25_102,
    mul_nonneg xwu xs25_102,
    _r.p_m,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs22_102,
    mul_nonneg _r.p_m xs25_102,
    mul_nonneg _r.p_N xs25_102,
    mul_nonneg _r.p_tl xh19,
    mul_nonneg _r.p_tl xs25_102,
    mul_nonneg _p.p_sa _r.p_zless,
    mul_nonneg _ee xh19,
    mul_nonneg _ee xs25_102,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.high,
    _r.lowF,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _n.reduced,
    valy52,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x11
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 53/96) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  have xwl := sub_nonneg.mpr _wl
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_102 : 0 ≤ s-(d+(((h-d)+1/4)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv7,valw102]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu _r.p_Nl,
    mul_nonneg xdl xvu,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu xh19,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    xs7_102,
    mul_nonneg _r.p_d3 xs7_102,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_R _p.p_sa,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_Nl xs7_102,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_az xs7_102,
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
lemma pay03x12
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 53/96) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_102 : 0 ≤ s-(d+(((h-d)+1/4)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv7,valw102]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have billd := _c.inner
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xdu,
    mul_nonneg xdu _side,
    mul_nonneg xvl _side,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xs7_102,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs7_102,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs7_102,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _side xs7_102,
    mul_nonneg _p.p_az xs7_102,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    mul_nonneg xh6 xs7_102,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy19,
    hz]

end Frankl.NearQuarter
