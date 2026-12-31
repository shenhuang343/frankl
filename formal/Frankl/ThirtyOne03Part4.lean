module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and third interval, part 4
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay03x19
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 3/16 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_111 : 0 ≤ s-(d+((2*(h-d)+1/8)+((h+d)+1/16))/2) := by
    linarith only [hs,valv26,valw111]
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_102 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv26,valw102]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xdl,
    mul_nonneg xdl xwl,
    mul_nonneg xdl xd0,
    mul_nonneg xdl _r.p_s0,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _side,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    xs26_111,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs26_111,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_R _p.p_sa,
    mul_nonneg _r.p_N xs26_102,
    mul_nonneg _r.p_Nl xs26_111,
    mul_nonneg _r.p_tl xs26_111,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs26_102 xs26_102,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy19,
    hz,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay03x20
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 3/16 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_102 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv26,valw102]
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_111 : 0 ≤ s-(d+((2*(h-d)+1/8)+((h+d)+1/16))/2) := by
    linarith only [hs,valv26,valw111]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have billd := _c.inner
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu xs26_102,
    mul_nonneg xdl xdl,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _side,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xs26_111,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs26_102,
    mul_nonneg _r.p_Nl xs26_111,
    mul_nonneg _side xs26_102,
    mul_nonneg _side xs26_111,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced,
    valy19,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x21
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 17/48 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_21 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw21]
  have billd := _c.inner
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xs2_21,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs2_21,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs2_21,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_R xs2_21,
    mul_nonneg _r.p_N xs2_21,
    mul_nonneg _r.p_Nl xs2_21,
    mul_nonneg _r.p_tl xs2_21,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs2_21 xs2_21,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay03x22
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 13/32)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/6)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 9/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwu := sub_nonneg.mpr _wu
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_102 : 0 ≤ s-(d+((3/4-(h-d))+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv117,valw102]
  have xvl := sub_nonneg.mpr _vl
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl xwu,
    mul_nonneg xdl xvu,
    mul_nonneg xdu xs117_102,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_s1,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xwu xs117_102,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d2 _r.p_ml,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs117_102,
    mul_nonneg _r.p_l xh9,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xs117_102,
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
lemma pay03x23
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 19/48)
    (_dl : 1/6 ≤ d) (_du : d ≤ 3/16)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 11/48)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 9/16) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv48 := line48 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs48_40 : 0 ≤ s-(d+(((h-d)+5/16)+(5/8))/2) := by
    linarith only [hs,valv48,valw40]
  have xwu := sub_nonneg.mpr _wu
  have valh254 := line254 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh254 := sub_nonneg.mpr valh254
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xdl,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _ee,
    mul_nonneg xvu xvu,
    mul_nonneg xvu xs48_40,
    mul_nonneg xwu _r.p_d2,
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
    mul_nonneg _r.p_l xh254,
    mul_nonneg _r.p_N xh254,
    mul_nonneg _r.p_tl xs48_40,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xs48_40,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    _r.high,
    valy4,
    hz,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _p.regular]

set_option maxHeartbeats 5000000 in
lemma pay03x24
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 5/32 ≤ d) (_du : d ≤ 3/16)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 9/16 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xdu _r.p_d3,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvl xwu,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _ee,
    mul_nonneg xwu _r.p_d2,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sa,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy19,
    hz,
    reflect]

end Frankl.NearQuarter
