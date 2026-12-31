module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and third interval, part 8
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay03x43
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 13/32 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 9/16 ≤ h+d) (_wu : h+d ≤ 29/48) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw127 := line127 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_127 : 0 ≤ s-(d+((2*(h-d))+((h+d)+1/16))/2) := by
    linarith only [hs,valv6,valw127]
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valh69 := line69 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh69 := sub_nonneg.mpr valh69
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xhu,
    mul_nonneg xhu _r.p_Nl,
    mul_nonneg xdl xvu,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu xs6_127,
    mul_nonneg xvl _ee,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu xs6_127,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xs6_127,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xh69,
    mul_nonneg _ee xs6_127,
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
lemma pay03x44
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/6 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv79 := line79 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_21 : 0 ≤ s-(d+((4*(h-d)-1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv79,valw21]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhu _r.p_Nl,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xdu _r.p_d3,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl _r.p_d2,
    mul_nonneg xvl _r.p_d3,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvu _ee,
    xwu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xs79_21,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xs79_21,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy4,
    hz,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay03x45
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/6 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv79 := line79 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_21 : 0 ≤ s-(d+((4*(h-d)-1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv79,valw21]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu _r.p_Nl,
    mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _side,
    mul_nonneg xvl _r.p_d3,
    mul_nonneg xvl _side,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xwu _r.p_d2,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs79_21,
    mul_nonneg _side xs79_21,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x46
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 23/48)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/6)
    (_vl : 13/48 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 9/16 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_40 : 0 ≤ s-(d+((2*(h-d))+(5/8))/2) := by
    linarith only [hs,valv6,valw40]
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valv28 := line28 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs28_40 : 0 ≤ s-(d+(((h-d)+5/16)+(5/8))/2) := by
    linarith only [hs,valv28,valw40]
  have valh60 := line60 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh60 := sub_nonneg.mpr valh60
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xvu,
    mul_nonneg xdu xs6_40,
    mul_nonneg xvl _ee,
    mul_nonneg xvl _p.p_az,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu xs28_40,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_m xs6_40,
    mul_nonneg _r.p_N xs6_40,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xh60,
    mul_nonneg _ee xs28_40,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar xs6_40,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy6,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x47
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 1/6 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 29/48 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw389 := line389 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_389 : 0 ≤ s-(d+((3*(h-d)-1/4)+(15/8-2*(h+d)))/2) := by
    linarith only [hs,valv11,valw389]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xdu _r.p_d3,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl _r.p_d2,
    mul_nonneg xvl _r.p_d3,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvu _ee,
    xwu,
    mul_nonneg xwu _r.p_d2,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xs11_389,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xs11_389,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy4,
    hz,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay03x48
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 1/6 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 29/48 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw389 := line389 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_389 : 0 ≤ s-(d+((3*(h-d)-1/4)+(15/8-2*(h+d)))/2) := by
    linarith only [hs,valv11,valw389]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _side,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _side,
    mul_nonneg xwu _r.p_d2,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xs11_389,
    mul_nonneg _r.p_N xs11_389,
    mul_nonneg _side xs11_389,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy4,
    hz]

end Frankl.NearQuarter
