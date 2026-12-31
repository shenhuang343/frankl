module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and third interval, part 3
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay03x13
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 29/96 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 11/96)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv113 := line113 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs113_111 : 0 ≤ s-(d+((2*(h-d)+5/32)+((h+d)+1/16))/2) := by
    linarith only [hs,valv113,valw111]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs113_102 : 0 ≤ s-(d+((2*(h-d)+5/32)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv113,valw102]
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs7_111 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)+1/16))/2) := by
    linarith only [hs,valv7,valw111]
  have billd := _c.inner
  linarith only [xdl,
    mul_nonneg xdl _r.p_Nl,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwl xwl,
    mul_nonneg xwl _r.p_zbase,
    mul_nonneg xwl _r.p_zless,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xs113_111,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs113_111,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_N xs113_102,
    mul_nonneg _r.p_tl xs7_111,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xh6 xs113_111,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay03x14
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_40 : 0 ≤ s-(d+(((h-d)+1/4)+(5/8))/2) := by
    linarith only [hs,valv7,valw40]
  have billd := _c.inner
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xvu xvu,
    mul_nonneg xvu xd0,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl _r.p_l,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_tl,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xs7_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs7_40,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l _r.p_zless,
    mul_nonneg _r.p_N xs7_40,
    mul_nonneg _r.p_tl xs7_40,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay03x15
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 25/48) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw266 := line266 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_266 : 0 ≤ s-(d+((3*(h-d))+(4*(h+d)-3/2))/2) := by
    linarith only [hs,valv2,valw266]
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb2 : 0 ≤ s-d-((3*(h-d))+(5/8))/2 := by
    linarith only [hs,valv2,mid]
  have xwu := sub_nonneg.mpr _wu
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have billd := _c.inner
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu xs2_266,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl xwl,
    mul_nonneg xwl xb2,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xb2,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs2_266,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_N xs2_266,
    mul_nonneg _r.p_Nl xb2,
    mul_nonneg _r.p_tl xb2,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _r.p_zless xb2,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy4,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x16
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
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xhu := sub_nonneg.mpr _hu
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
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_71 : 0 ≤ s-(d+((1/2)+(3*(h+d)-1))/2) := by
    linarith only [hs,valv3,valw71]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xhu,
    mul_nonneg xhu _r.p_Nl,
    mul_nonneg xdl xdl,
    mul_nonneg xdl xvu,
    mul_nonneg xdu xb3,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu xb3,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs3_71,
    mul_nonneg _r.p_N xs3_71,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xb3,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy6,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x17
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/6 ≤ d) (_du : d ≤ 3/16)
    (_vl : 7/48 ≤ h-d) (_vu : h-d ≤ 5/24)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 9/16) : False := by
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv48 := line48 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs48_102 : 0 ≤ s-(d+(((h-d)+5/16)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv48,valw102]
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs26_102 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv26,valw102]
  have billd := _c.inner
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu _r.p_tu,
    mul_nonneg xhu _r.p_tv,
    mul_nonneg xhu xs48_102,
    mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tv,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m xs48_102,
    mul_nonneg _r.p_N xs26_102,
    mul_nonneg _r.p_tl xs48_102,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy4,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x18
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 3/16 ≤ d) (_du : d ≤ 5/24)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 7/48)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv33 := line33 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb33 : 0 ≤ s-d-((4*(h-d)-1/8)+(5/8))/2 := by
    linarith only [hs,valv33,mid]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs33_71 : 0 ≤ s-(d+((4*(h-d)-1/8)+(3*(h+d)-1))/2) := by
    linarith only [hs,valv33,valw71]
  have billd := _c.inner
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xwl _r.p_l,
    mul_nonneg xwu xwu,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xb33,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg xd0 xb33,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs33_71,
    mul_nonneg _r.p_N xs33_71,
    mul_nonneg _r.p_N xb33,
    mul_nonneg _r.p_Nl xb33,
    mul_nonneg _r.p_tl xs33_71,
    mul_nonneg _r.p_tl xb33,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy9,
    hz]

end Frankl.NearQuarter
