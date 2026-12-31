module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and third interval, part 9
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay03x49
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/8 ≤ d) (_du : d ≤ 7/48)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_21 : 0 ≤ s-(d+((1-(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv4,valw21]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy11 := line11 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl _r.p_d3,
    mul_nonneg xvl _r.p_s0,
    mul_nonneg xvl _r.p_Nu,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _ee,
    mul_nonneg xwu xs4_21,
    _r.p_N,
    _r.p_Nl,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xs4_21,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.high,
    _r.lowF,
    valy11,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay03x50
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 15/32)
    (_dl : 11/64 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 9/32)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 21/32) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_1 : 0 ≤ s-(d+((3*(h-d)-1/4)+((h+d)))/2) := by
    linarith only [hs,valv11,valw1]
  have xwl := sub_nonneg.mpr _wl
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [xdu,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xdu _r.p_d3,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvl xwu,
    mul_nonneg xvu xs11_1,
    mul_nonneg xwl _ee,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd0 xs11_1,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs11_1,
    mul_nonneg _r.p_Nl xs11_1,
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
lemma pay03x51
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 15/32)
    (_dl : 11/64 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 9/32)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 21/32) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_1 : 0 ≤ s-(d+((3*(h-d)-1/4)+((h+d)))/2) := by
    linarith only [hs,valv11,valw1]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _side,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _side,
    mul_nonneg xvu xs11_1,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd0 xs11_1,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs11_1,
    mul_nonneg _r.p_Nl xs11_1,
    mul_nonneg _side xs11_1,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x52
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 29/64 ≤ h) (_hu : h ≤ 15/32)
    (_dl : 5/32 ≤ d) (_du : d ≤ 3/16)
    (_vl : 9/32 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 21/32) : False := by
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv28 := line28 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs28_1 : 0 ≤ s-(d+(((h-d)+5/16)+((h+d)))/2) := by
    linarith only [hs,valv28,valw1]
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu xs28_1,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvl _ee,
    mul_nonneg xvl _p.p_az,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwl xwl,
    mul_nonneg xwl _ee,
    mul_nonneg xwu _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs28_1,
    mul_nonneg _r.p_m _r.p_e,
    mul_nonneg _r.p_N xs28_1,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xs28_1,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar xs28_1,
    mul_nonneg _r.p_zbase xs28_1,
    _r.high,
    valy19,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay03x53
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 15/32 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 7/48 ≤ d) (_du : d ≤ 3/16)
    (_vl : 9/32 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv28 := line28 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs28_40 : 0 ≤ s-(d+(((h-d)+5/16)+(5/8))/2) := by
    linarith only [hs,valv28,valw40]
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs6_40 : 0 ≤ s-(d+((2*(h-d))+(5/8))/2) := by
    linarith only [hs,valv6,valw40]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xhl _r.p_zbase,
    mul_nonneg xhu _r.p_l,
    mul_nonneg xhu xs28_40,
    mul_nonneg xdu xdu,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _ee,
    mul_nonneg xwu xs28_40,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd0 _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs28_40,
    mul_nonneg _r.p_N xs6_40,
    mul_nonneg _r.p_tl xs28_40,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_az,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xs28_40,
    mul_nonneg _r.p_zbase xs28_40,
    _r.high,
    valy19,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _r.capZ,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay03x54
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 23/48 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_1 : 0 ≤ s-(d+((1-(h-d))+((h+d)))/2) := by
    linarith only [hs,valv4,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl _ee,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwl xd0,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwu xs4_1,
    _r.p_N,
    _r.p_Nl,
    _p.p_ar,
    mul_nonneg xd0 _r.p_Nl,
    mul_nonneg _r.p_d2 _r.p_ml,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs4_1,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xs4_1,
    mul_nonneg _p.p_ar _g.p_s2,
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

end Frankl.NearQuarter
