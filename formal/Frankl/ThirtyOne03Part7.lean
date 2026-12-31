module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and third interval, part 7
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay03x37
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 3/16 ≤ d) (_du : d ≤ 5/24)
    (_vl : 11/48 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv78 := line78 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs78_1 : 0 ≤ s-(d+((1-2*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv78,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xdl xwl,
    mul_nonneg xdl xd0,
    mul_nonneg xvu xwl,
    mul_nonneg xvu xd0,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _ee,
    mul_nonneg xwl _r.p_s1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs78_1,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy9,
    hz,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay03x38
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 3/16 ≤ d) (_du : d ≤ 5/24)
    (_vl : 11/48 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  have xvu := sub_nonneg.mpr _vu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv78 := line78 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs78_1 : 0 ≤ s-(d+((1-2*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv78,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xwl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvu xd0,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xwl xwl,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs78_1,
    mul_nonneg _side xs78_1,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy9,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x39
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 5/24 ≤ d) (_du : d ≤ 11/48)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 31/48 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_1 : 0 ≤ s-(d+((3/4-(h-d))+((h+d)))/2) := by
    linarith only [hs,valv117,valw1]
  have billd := _c.inner
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy52 := line52 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl _r.p_s0,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _r.p_tl,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xs117_1,
    mul_nonneg _r.p_d2 xs117_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs117_1,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs117_1,
    mul_nonneg _r.p_l _r.p_zless,
    mul_nonneg _r.p_R xs117_1,
    mul_nonneg _r.p_tl xs117_1,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy52,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x40
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _p.p_sa,
    mul_nonneg xvu _ee,
    mul_nonneg xwl _r.p_l,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_az,
    _r.p_N,
    _p.p_ar,
    xs3_15,
    mul_nonneg _r.p_d3 xs3_15,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s0 xs3_15,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_15,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs3_15,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_R xs3_15,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_Nl _r.p_e,
    mul_nonneg _r.p_tl xs3_15,
    mul_nonneg _p.p_sa xs3_15,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar xh52,
    _r.high,
    reflect,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay03x41
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_1 : 0 ≤ s-(d+((1/2)+((h+d)))/2) := by
    linarith only [hs,valv3,valw1]
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  linarith only [xdu,
    mul_nonneg xdu _r.p_s0,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    _r.p_Nl,
    _ee,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs3_1,
    mul_nonneg _r.p_Nl xh4,
    mul_nonneg _ee _g.p_s2,
    _r.high,
    _r.lowF,
    _r.failed,
    (_o (by linarith only [_du])).reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay03x42
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 5/32)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 9/16) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_102 : 0 ≤ s-(d+((2*(h-d))+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv6,valw102]
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu xs6_102,
    mul_nonneg xvl xvl,
    mul_nonneg xvl xs6_102,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu xh19,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xs6_102,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xh19,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy6,
    hz]

end Frankl.NearQuarter
