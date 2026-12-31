module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 5
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x25
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 21/64)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 3/32 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 17/32) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb7 : 0 ≤ s-d-(((h-d)+1/4)+(5/8))/2 := by
    linarith only [hs,valv7,mid]
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_71 : 0 ≤ s-(d+(((h-d)+1/4)+(3*(h+d)-1))/2) := by
    linarith only [hs,valv7,valw71]
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [xvu,
    mul_nonneg xvu xd0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _ee,
    mul_nonneg xvu xh6,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xb7,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb7,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs7_71,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _r.p_zless,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_R xb7,
    mul_nonneg _r.p_N xs7_71,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xb7,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xh6 xb7,
    mul_nonneg xs7_71 xs7_71,
    mul_nonneg xs7_71 xb7,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x26
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 13/64 ≤ d) (_du : d ≤ 7/32)
    (_vl : 3/32 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 17/32 ≤ h+d) (_wu : h+d ≤ 53/96) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw267 := line267 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_267 : 0 ≤ s-(d+(((h-d)+1/4)+(2*(h+d)-15/32))/2) := by
    linarith only [hs,valv7,valw267]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have billd := _c.inner
  unfold nextScale at billd
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy69 := line69 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _p.p_sb,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_m,
    mul_nonneg xvu _r.p_tv,
    xwl,
    mul_nonneg xwl _r.p_s0,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_zless,
    _r.p_m,
    _r.p_N,
    xs7_267,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_d2 xs7_267,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs7_267,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_R xs7_267,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs7_267,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_zless xs7_267,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy69,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x27
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 29/96 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 11/96)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xdl := sub_nonneg.mpr _dl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv113 := line113 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs113_111 : 0 ≤ s-(d+((2*(h-d)+5/32)+((h+d)+1/16))/2) := by
    linarith only [hs,valv113,valw111]
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_102 : 0 ≤ s-(d+(((h-d)+1/4)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv7,valw102]
  have xs113_102 : 0 ≤ s-(d+((2*(h-d)+5/32)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv113,valw102]
  have xs7_111 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)+1/16))/2) := by
    linarith only [hs,valv7,valw111]
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl xvl,
    mul_nonneg xhl xwl,
    mul_nonneg xhl _p.p_sb,
    xdl,
    mul_nonneg xdl _r.p_Nl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xvl xvl,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xs113_111,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs7_102,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_N xs113_102,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs7_111,
    mul_nonneg _r.p_tu xs113_111,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs113_111,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _r.p_zless xs7_111,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x28
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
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
  unfold nextScale at billd
  linarith only [mul_nonneg xvu xvu,
    mul_nonneg xvu xd0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xwl _r.p_l,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs7_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l _r.p_zless,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs7_40,
    mul_nonneg _r.p_N xs7_40,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs7_40,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x29
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 9/16) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_102 : 0 ≤ s-(d+(((h-d)+1/4)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv7,valw102]
  have xvu := sub_nonneg.mpr _vu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu _p.p_sb,
    mul_nonneg xdu xdu,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl xwu,
    mul_nonneg xvl xs7_102,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_N,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs7_102,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs7_102,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xs7_102,
    mul_nonneg _ee xh19,
    mul_nonneg _ee xs7_102,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.high,
    valy9,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay02x30
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 3/16 ≤ d) (_du : d ≤ 5/24)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 7/48)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv33 := line33 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb33 : 0 ≤ s-d-((4*(h-d)-1/8)+(5/8))/2 := by
    linarith only [hs,valv33,mid]
  have xwu := sub_nonneg.mpr _wu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs33_71 : 0 ≤ s-(d+((4*(h-d)-1/8)+(3*(h+d)-1))/2) := by
    linarith only [hs,valv33,valw71]
  have billd := _c.inner
  unfold nextScale at billd
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _p.p_sb,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xwl xb33,
    mul_nonneg xwu xwu,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xb33,
    mul_nonneg xd0 xb33,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs33_71,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_N xs33_71,
    mul_nonneg _r.p_N xb33,
    mul_nonneg _r.p_Nl xb33,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs33_71,
    mul_nonneg _r.p_tl xb33,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy9,
    hz]

end Frankl.NearQuarter
