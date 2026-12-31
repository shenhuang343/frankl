module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 6
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x31
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 17/48)
    (_dl : 3/16 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_111 : 0 ≤ s-(d+((3*(h-d))+((h+d)+1/16))/2) := by
    linarith only [hs,valv2,valw111]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xhl,
    mul_nonneg xhl _p.p_sa,
    mul_nonneg xhl _r.p_zless,
    mul_nonneg xhl xh4,
    mul_nonneg xvl xvl,
    _r.p_N,
    xs2_111,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs2_111,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _side,
    mul_nonneg _ee _r.p_zless,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy19,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x32
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 17/48)
    (_dl : 3/16 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_111 : 0 ≤ s-(d+((3*(h-d))+((h+d)+1/16))/2) := by
    linarith only [hs,valv2,valw111]
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_102 : 0 ≤ s-(d+((3*(h-d))+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv2,valw102]
  have billd := _c.inner
  unfold nextScale at billd
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xhl,
    mul_nonneg xhl _r.p_tv,
    mul_nonneg xhl _p.p_sb,
    mul_nonneg xhl _g.p_s2,
    mul_nonneg xhl _r.p_zless,
    mul_nonneg xhl xh4,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _side,
    _r.p_m,
    _r.p_N,
    xs2_111,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs2_102,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_N xs2_111,
    mul_nonneg _r.p_Nl xs2_111,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xs2_111,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy19,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x33
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 17/48 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 3/16 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have valh155 := line155 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh155 := sub_nonneg.mpr valh155
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_40 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/8))/2) := by
    linarith only [hs,valv26,valw40]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_111 : 0 ≤ s-(d+((2*(h-d)+1/8)+((h+d)+1/16))/2) := by
    linarith only [hs,valv26,valw111]
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_102 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv26,valw102]
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl xvl,
    mul_nonneg xhl _r.p_tl,
    mul_nonneg xhl xh155,
    mul_nonneg xhu _p.p_sb,
    mul_nonneg xvl xvl,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu xs26_40,
    _r.p_N,
    xs26_40,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs26_40,
    mul_nonneg _r.p_s1 xs26_111,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs26_102,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs26_102,
    mul_nonneg _r.p_Nl xs26_40,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs26_102,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tu xs26_40,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs26_40,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs26_102 xs26_102,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x34
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 17/48 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have valh155 := line155 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh155 := sub_nonneg.mpr valh155
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_21 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw21]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhu _p.p_sb,
    mul_nonneg xdu _r.p_tl,
    xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xvl xh155,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_N,
    xs2_21,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs2_21,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs2_21,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs2_21,
    mul_nonneg _r.p_N xs2_21,
    mul_nonneg _r.p_Nl xs2_21,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs2_21,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs2_21 xs2_21,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x35
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_1 : 0 ≤ s-(d+((1/2)+((h+d)))/2) := by
    linarith only [hs,valv3,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xdu,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_Nl,
    _r.p_l,
    _r.p_N,
    _p.p_sb,
    xs3_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs3_1,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy9,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x36
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 13/32)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 9/16 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwl := sub_nonneg.mpr _wl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_40 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/8))/2) := by
    linarith only [hs,valv26,valw40]
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have billd := _c.inner
  unfold nextScale at billd
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhl xwl,
    mul_nonneg xhl _p.p_sa,
    mul_nonneg xhl _ee,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _ee,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_N,
    xs26_40,
    mul_nonneg _r.p_d3 xs26_40,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs26_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs26_40,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xh9 xs26_40,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    reflect]

end Frankl.NearQuarter
