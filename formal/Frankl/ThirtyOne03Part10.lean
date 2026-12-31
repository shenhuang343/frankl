module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and third interval, part 10
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay03x55
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 23/48)
    (_dl : 3/16 ≤ d) (_du : d ≤ 5/24)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_1 : 0 ≤ s-(d+((3*(h-d)-1/4)+((h+d)))/2) := by
    linarith only [hs,valv11,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xdl xvu,
    xdl,
    mul_nonneg xdl xd0,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl _p.p_az,
    mul_nonneg xwl _r.p_Nl,
    mul_nonneg xwl _ee,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xs11_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs11_1,
    mul_nonneg _r.p_Nl xs11_1,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_az,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar xs11_1,
    mul_nonneg _r.p_zless xs11_1,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy9,
    hz,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay03x56
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 23/48)
    (_dl : 3/16 ≤ d) (_du : d ≤ 5/24)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_1 : 0 ≤ s-(d+((3*(h-d)-1/4)+((h+d)))/2) := by
    linarith only [hs,valv11,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xdl,
    mul_nonneg xdl xvu,
    mul_nonneg xdl xd0,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl _side,
    mul_nonneg xwl _r.p_Nl,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xs11_1,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs11_1,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs11_1,
    mul_nonneg _r.p_Nl xs11_1,
    mul_nonneg _side xs11_1,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs11_1 xs11_1,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy9,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x57
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_15 : 0 ≤ s-(d+((2*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv6,valw15]
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have valh31 := line31 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh31 := sub_nonneg.mpr valh31
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  linarith only [mul_nonneg xhu xwl,
    mul_nonneg xhu xs6_15,
    mul_nonneg xdl _r.p_l,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvl _p.p_az,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu xs6_15,
    mul_nonneg xwl _r.p_l,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_az,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_hmax xs6_15,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs6_15,
    mul_nonneg _r.p_ml xs6_15,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_Nl _r.p_e,
    mul_nonneg _r.p_tl xs6_15,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _p.p_sa xs6_15,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar xh31,
    mul_nonneg _r.p_zbase xs6_15,
    _r.high,
    reflect,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _p.regular,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay03x58
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_1 : 0 ≤ s-(d+((1-(h-d))+((h+d)))/2) := by
    linarith only [hs,valv4,valw1]
  have xwu := sub_nonneg.mpr _wu
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xhl,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xdu xvl,
    mul_nonneg xdu xs4_1,
    mul_nonneg xvl xwu,
    mul_nonneg xwu xs4_1,
    _r.p_N,
    _r.p_Nl,
    _p.p_ar,
    mul_nonneg _r.p_d2 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _p.p_az,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs4_1,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xs4_1,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy6,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x59
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_15 : 0 ≤ s-(d+((1-(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv4,valw15]
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl xhu,
    mul_nonneg xhu xwl,
    mul_nonneg xhu xs4_15,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _p.p_sa,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _p.p_az,
    _r.p_N,
    _r.p_Nl,
    _p.p_ar,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs4_15,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xh102,
    mul_nonneg _ee xs4_15,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.capZ,
    valy6,
    hz,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay03x60
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv9,valw3]
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv9,valw15]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xhl xhu,
    mul_nonneg xhl xvu,
    mul_nonneg xhu _p.p_sa,
    mul_nonneg xdl _ee,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl xs9_3,
    mul_nonneg xvu xs9_15,
    _r.p_N,
    _r.p_Nl,
    _p.p_ar,
    xs9_15,
    mul_nonneg xd0 _side,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs9_15,
    mul_nonneg _r.p_ml xs9_3,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_N xs9_15,
    mul_nonneg _r.p_Nl _r.p_e,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _p.p_sa xs9_3,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _r.p_e xs9_15,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xh102 xs9_15,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy4,
    hz,
    reflect,
    _r.capZ]

end Frankl.NearQuarter
