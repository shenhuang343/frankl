module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 4
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x19
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 29/96)
    (_dl : 5/24 ≤ d) (_du : d ≤ 7/32)
    (_vl : 7/96 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 25/48) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw266 := line266 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_266 : 0 ≤ s-(d+((4*(h-d))+(4*(h+d)-3/2))/2) := by
    linarith only [hs,valv25,valw266]
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb25 : 0 ≤ s-d-((4*(h-d))+(5/8))/2 := by
    linarith only [hs,valv25,mid]
  have valv113 := line113 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xb113 : 0 ≤ s-d-((2*(h-d)+5/32)+(5/8))/2 := by
    linarith only [hs,valv113,mid]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have xs113_266 : 0 ≤ s-(d+((2*(h-d)+5/32)+(4*(h+d)-3/2))/2) := by
    linarith only [hs,valv113,valw266]
  have valv164 := line164 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs164_266 : 0 ≤ s-(d+((3*(h-d)+5/64)+(4*(h+d)-3/2))/2) := by
    linarith only [hs,valv164,valw266]
  linarith only [mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwl _p.p_sb,
    mul_nonneg xwu xs25_266,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xb25,
    xb113,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg xd0 xb25,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb25,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs113_266,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_R xb113,
    mul_nonneg _r.p_N xs25_266,
    mul_nonneg _r.p_N xs164_266,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xb113,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee xb25,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_sb xb113,
    mul_nonneg xs25_266 xs25_266,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x20
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 29/96)
    (_dl : 7/32 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 49/96 ≤ h+d) (_wu : h+d ≤ 25/48) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw266 := line266 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_266 : 0 ≤ s-(d+((4*(h-d))+(4*(h+d)-3/2))/2) := by
    linarith only [hs,valv25,valw266]
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb25 : 0 ≤ s-d-((4*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv25,mid]
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [mul_nonneg xhl _p.p_sb,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xwu _r.p_tu,
    mul_nonneg xwu _g.p_s2,
    mul_nonneg xwu xs25_266,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xb25,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_266,
    mul_nonneg _r.p_s1 xb25,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_R xb25,
    mul_nonneg _r.p_N xs25_266,
    mul_nonneg _r.p_N xb25,
    mul_nonneg _r.p_Nl xs25_266,
    mul_nonneg _r.p_Nl xb25,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs25_266,
    mul_nonneg _r.p_tl xb25,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs25_266 xs25_266,
    mul_nonneg xb25 xb25,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x21
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 7/32 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xvl := sub_nonneg.mpr _vl
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_71 : 0 ≤ s-(d+((4*(h-d))+(3*(h+d)-1))/2) := by
    linarith only [hs,valv25,valw71]
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb25 : 0 ≤ s-d-((4*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv25,mid]
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_111 : 0 ≤ s-(d+((4*(h-d))+((h+d)+1/16))/2) := by
    linarith only [hs,valv25,valw111]
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvl xh19,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl _p.p_sb,
    mul_nonneg xwl xh19,
    mul_nonneg xwu xs25_71,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xb25,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_111,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs25_71,
    mul_nonneg _r.p_l xb25,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xs25_71,
    mul_nonneg _r.p_Nl xs25_111,
    mul_nonneg _r.p_Nl xb25,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs25_111,
    mul_nonneg _r.p_tu xb25,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xb25,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs25_71 xs25_71,
    mul_nonneg xb25 xb25,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x22
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 9/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_111 : 0 ≤ s-(d+((4*(h-d))+((h+d)+1/16))/2) := by
    linarith only [hs,valv25,valw111]
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs22_111 : 0 ≤ s-(d+((2*(h-d)+1/8)+((h+d)+1/16))/2) := by
    linarith only [hs,valv22,valw111]
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [mul_nonneg xhl _r.p_tl,
    xdl,
    mul_nonneg xdl _r.p_Nl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl xwl,
    mul_nonneg xwl xh19,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd0 xs25_111,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_111,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs25_111,
    mul_nonneg _r.p_Nl xs25_111,
    mul_nonneg _r.p_tl xs22_111,
    mul_nonneg _r.p_tu xs25_111,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs25_111,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs25_111 xs25_111,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x23
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_40 : 0 ≤ s-(d+((4*(h-d))+(5/8))/2) := by
    linarith only [hs,valv25,valw40]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_102 : 0 ≤ s-(d+((4*(h-d))+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv25,valw102]
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_111 : 0 ≤ s-(d+((4*(h-d))+((h+d)+1/16))/2) := by
    linarith only [hs,valv25,valw111]
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [xhl,
    mul_nonneg xhl _p.p_sb,
    mul_nonneg xhl _g.p_s2,
    mul_nonneg xhl _r.p_zless,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xs25_40,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg xd0 xs25_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_40,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_N xs25_102,
    mul_nonneg _r.p_Nl xs25_40,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs25_102,
    mul_nonneg _r.p_tl xs25_111,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs25_40 xs25_40,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x24
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 17/32) : False := by
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_71 : 0 ≤ s-(d+(((h-d)+1/4)+(3*(h+d)-1))/2) := by
    linarith only [hs,valv7,valw71]
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb7 : 0 ≤ s-d-(((h-d)+1/4)+(5/8))/2 := by
    linarith only [hs,valv7,mid]
  have billd := _c.inner
  unfold nextScale at billd
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xhu,
    mul_nonneg xhu xs7_71,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _ee,
    mul_nonneg xwl xwl,
    mul_nonneg xwl _p.p_sb,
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
    mul_nonneg _r.p_R xb7,
    mul_nonneg _r.p_N xs7_71,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xb7,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs7_71 xb7,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy19,
    hz]

end Frankl.NearQuarter
