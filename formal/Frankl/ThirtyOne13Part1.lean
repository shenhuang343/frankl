module

public import Frankl.ThirtyOneLines

/-!
# Intermediate maximum and third interval, part 1
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay13x1
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 31/48) : False := by
  have xdu := sub_nonneg.mpr _du
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_1 : 0 ≤ s-(d+((4*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv25,valw1]
  have billc := _c.outer
  linarith only [mul_nonneg xdu xd1,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xs25_1,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    mul_nonneg xd1 _r.p_l,
    mul_nonneg xd1 _r.p_m,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs25_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs25_1,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_m xs25_1,
    mul_nonneg _r.p_N xs25_1,
    mul_nonneg _r.p_tl _g.p_s2,
    mul_nonneg _r.p_tl xs25_1,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _r.p_zless,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xs25_1,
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
lemma pay13x2
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_21 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw21]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_40 : 0 ≤ s-(d+((3*(h-d))+(5/8))/2) := by
    linarith only [hs,valv2,valw40]
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  linarith only [mul_nonneg xwl xwl,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    _side,
    xs2_21,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _side,
    mul_nonneg _r.p_s1 xs2_21,
    mul_nonneg _r.p_s1 xs2_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_R xs2_21,
    mul_nonneg _r.p_N xs2_40,
    mul_nonneg _r.p_Nl xs2_40,
    mul_nonneg _r.p_tl xs2_40,
    mul_nonneg _p.p_sa _g.p_s2,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _r.p_zbase xh4,
    mul_nonneg xh4 xh4,
    mul_nonneg xs2_40 xs2_40,
    _r.high,
    _r.lowF,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay13x3
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_40 : 0 ≤ s-(d+((3*(h-d))+(5/8))/2) := by
    linarith only [hs,valv2,valw40]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_21 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw21]
  have billd := _c.inner
  linarith only [mul_nonneg xhl xh4,
    mul_nonneg xdu _side,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu xs2_40,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_l,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs2_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs2_40,
    mul_nonneg _r.p_Nl xs2_40,
    mul_nonneg _side xh4,
    mul_nonneg _side xs2_40,
    mul_nonneg _r.p_tu xs2_21,
    mul_nonneg _r.p_tv xs2_21,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xh4 xh4,
    mul_nonneg xs2_40 xs2_40,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay13x4
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwl := sub_nonneg.mpr _wl
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv38 := line38 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs38_21 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv38,valw21]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billd := _c.inner
  linarith only [mul_nonneg xhl xhl,
    mul_nonneg xhl xwl,
    mul_nonneg xhu xdu,
    mul_nonneg xdu xwu,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xs38_21,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs38_21,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs38_21,
    mul_nonneg _r.p_ml xs38_21,
    mul_nonneg _r.p_N xs38_21,
    mul_nonneg _r.p_Nl xs38_21,
    mul_nonneg _r.p_tl xs38_21,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs38_21 xs38_21,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay13x5
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 13/16) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv7,valw15]
  have xwl := sub_nonneg.mpr _wl
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhu _r.p_m,
    mul_nonneg xvu xd1,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu xs7_15,
    mul_nonneg xwl _p.p_sa,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    _side,
    xs7_15,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _p.p_sa,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs7_15,
    mul_nonneg _r.p_ml xs7_3,
    mul_nonneg _r.p_l _p.p_sa,
    mul_nonneg _r.p_R xs7_15,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_N xs7_3,
    mul_nonneg _r.p_Nl _r.p_e,
    mul_nonneg _r.p_Nl xs7_3,
    mul_nonneg _r.p_tl xs7_15,
    mul_nonneg _p.p_sa _side,
    mul_nonneg _p.p_sa xs7_15,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _side _r.p_zless,
    mul_nonneg xs7_3 xs7_15,
    _r.high,
    reflect,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay13x6
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 13/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv7,valw15]
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  linarith only [mul_nonneg xhl _p.p_sa,
    mul_nonneg xhu xs7_15,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu xs7_15,
    mul_nonneg xwl _p.p_sa,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs7_15,
    mul_nonneg _r.p_ml xs7_3,
    mul_nonneg _r.p_l _p.p_sa,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_m xs7_3,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_N xs7_3,
    mul_nonneg _r.p_Nl _r.p_e,
    mul_nonneg _r.p_Nl xs7_3,
    mul_nonneg _side xs7_3,
    mul_nonneg _side xs7_15,
    mul_nonneg _p.p_sa xs7_15,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _r.p_zbase xs7_15,
    _r.high,
    reflect,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd]

end Frankl.NearQuarter
