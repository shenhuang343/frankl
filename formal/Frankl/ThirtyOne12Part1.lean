module

public import Frankl.ThirtyOneLines

/-!
# Intermediate maximum and second interval, part 1
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay12x1
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 1/4 ≤ d) (_du : d ≤ 7/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_102 : 0 ≤ s-(d+((5*(h-d))+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv64,valw102]
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  linarith only [mul_nonneg xhu _r.p_s0,
    mul_nonneg xhu _g.p_s2,
    mul_nonneg xhu _side,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _side,
    xd1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    xs64_102,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs64_102,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xh11,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_Nl xs64_102,
    mul_nonneg _r.p_tl xs64_102,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _p.p_sa _g.p_s2,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs64_102 xs64_102,
    _r.high,
    _r.lowF,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _g.pairs]

set_option maxHeartbeats 5000000 in
lemma pay12x2
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 1/4 ≤ d) (_du : d ≤ 7/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_102 : 0 ≤ s-(d+((5*(h-d))+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv64,valw102]
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  have billk := _o.outer
  linarith only [mul_nonneg xhu _r.p_s0,
    mul_nonneg xhu _g.p_s2,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _g.p_s2,
    xd1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _side,
    _p.p_sa,
    xs64_102,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _side,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs64_102,
    mul_nonneg _r.p_ml xs64_102,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_Nl xs64_102,
    mul_nonneg _side _g.p_s2,
    mul_nonneg _p.p_sa _g.p_s2,
    mul_nonneg _r.p_zless xs64_102,
    _r.high,
    _r.lowF,
    _r.failed,
    billk,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay12x3
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 31/48) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_40 : 0 ≤ s-(d+((4*(h-d))+(5/8))/2) := by
    linarith only [hs,valv25,valw40]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_1 : 0 ≤ s-(d+((4*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv25,valw1]
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  linarith only [mul_nonneg xvu _side,
    mul_nonneg xwl xwl,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xs25_40,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs25_40,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _side,
    mul_nonneg _r.p_s1 xs25_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs25_1,
    mul_nonneg _r.p_Nl xs25_40,
    mul_nonneg _r.p_tl xh19,
    mul_nonneg _r.p_tl xs25_40,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _g.p_s2 _g.p_s2,
    mul_nonneg xh19 xh19,
    mul_nonneg xs25_1 xs25_1,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay12x4
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 31/48) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_1 : 0 ≤ s-(d+((4*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv25,valw1]
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_40 : 0 ≤ s-(d+((4*(h-d))+(5/8))/2) := by
    linarith only [hs,valv25,valw40]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have valh28 := line28 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh28 := sub_nonneg.mpr valh28
  have billk := _o.outer
  linarith only [mul_nonneg xhu xwu,
    mul_nonneg xhu _g.p_s2,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xs25_1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xs25_40,
    mul_nonneg xd1 _r.p_l,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs25_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xh6,
    mul_nonneg _r.p_N xs25_1,
    mul_nonneg _r.p_Nl xs25_40,
    mul_nonneg _side _g.p_s2,
    mul_nonneg _side xh6,
    mul_nonneg _side xh28,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    billk,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay12x5
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 7/24)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_21 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv22,valw21]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu _r.p_tu,
    xwu,
    mul_nonneg xwu _r.p_d3,
    mul_nonneg xwu _r.p_Nl,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xs22_21,
    mul_nonneg xd1 _r.p_l,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs22_21,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_21,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs22_21,
    mul_nonneg _r.p_Nl xs22_21,
    mul_nonneg _r.p_tl xs22_21,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs22_21 xs22_21,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay12x6
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 13/48 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_40 : 0 ≤ s-(d+((4*(h-d))+(5/8))/2) := by
    linarith only [hs,valv25,valw40]
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs56_40 : 0 ≤ s-(d+((3*(h-d)+1/16)+(5/8))/2) := by
    linarith only [hs,valv56,valw40]
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [mul_nonneg xhl xvl,
    mul_nonneg xhl xh4,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xs25_40,
    mul_nonneg xwl _r.p_tv,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd1 _r.p_l,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs56_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l _r.p_zless,
    mul_nonneg _r.p_N xs25_40,
    mul_nonneg _r.p_tl xs56_40,
    mul_nonneg _r.p_tu xs25_40,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs25_40,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs25_40 xs25_40,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

end Frankl.NearQuarter
