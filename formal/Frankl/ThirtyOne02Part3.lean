module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 3
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x13
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_71 : 0 ≤ s-(d+((5*(h-d))+(3*(h+d)-1))/2) := by
    linarith only [hs,valv64,valw71]
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb64 : 0 ≤ s-d-((5*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv64,mid]
  linarith only [mul_nonneg xdu _p.p_sa,
    mul_nonneg xdu xs64_71,
    mul_nonneg xvl xs64_71,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _side,
    mul_nonneg xwu xb64,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 xs64_71,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb64,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs64_71,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_N xs64_71,
    mul_nonneg _r.p_Nl xs64_71,
    mul_nonneg _r.p_tl xs64_71,
    mul_nonneg _r.p_tl xb64,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa _g.p_s2,
    mul_nonneg _p.p_sa _side,
    mul_nonneg _ee xb64,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs64_71,
    mul_nonneg _g.p_s2 xs64_71,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _r.capR,
    _g.second,
    _g.pairs]

set_option maxHeartbeats 5000000 in
lemma pay02x14
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_71 : 0 ≤ s-(d+((5*(h-d))+(3*(h+d)-1))/2) := by
    linarith only [hs,valv64,valw71]
  have xvu := sub_nonneg.mpr _vu
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb64 : 0 ≤ s-d-((5*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv64,mid]
  have billk := _o.outer
  linarith only [mul_nonneg xvl xs64_71,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _g.p_s2,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _side,
    xs64_71,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_s0 _side,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb64,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs64_71,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_R xb64,
    mul_nonneg _r.p_N xs64_71,
    mul_nonneg _r.p_Nl xs64_71,
    mul_nonneg _side _g.p_s2,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _g.p_s2 xs64_71,
    mul_nonneg _r.p_zless xb64,
    _r.failed,
    billk,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.pairs]

set_option maxHeartbeats 5000000 in
lemma pay02x15
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 13/48 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 7/32 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 25/48) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb22 : 0 ≤ s-d-((2*(h-d)+1/8)+(3/2-4*d))/2 := by
    linarith only [hs,valv22,mid]
  have xwu := sub_nonneg.mpr _wu
  have valw266 := line266 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_266 : 0 ≤ s-(d+((2*(h-d)+1/8)+(4*(h+d)-3/2))/2) := by
    linarith only [hs,valv22,valw266]
  have billk := _o.outer
  linarith only [xdu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh11,
    mul_nonneg xwl xb22,
    mul_nonneg xwu xs22_266,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    xb22,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m xs22_266,
    mul_nonneg _r.p_R xb22,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_N xs22_266,
    mul_nonneg _r.p_Nl xs22_266,
    mul_nonneg _r.p_Nl xb22,
    mul_nonneg _r.p_tl xs22_266,
    mul_nonneg _r.p_tl xb22,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    billk,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x16
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 9/32 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 5/24 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 49/96) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw447 := line447 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_447 : 0 ≤ s-(d+((4*(h-d))+(5*(h+d)-2))/2) := by
    linarith only [hs,valv25,valw447]
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb25 : 0 ≤ s-d-((4*(h-d))+(5/8))/2 := by
    linarith only [hs,valv25,mid]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [mul_nonneg xhl _p.p_sb,
    mul_nonneg xhu _ee,
    mul_nonneg xhu xs25_447,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xvl _r.p_zless,
    mul_nonneg xwl _r.p_s0,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xb25,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs25_447,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_N xs25_447,
    mul_nonneg _r.p_Nl xb25,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xb25,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x17
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 9/32 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 7/32 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 7/96)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 25/48) : False := by
  have xhu := sub_nonneg.mpr _hu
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
  linarith only [mul_nonneg xhu _r.p_tu,
    mul_nonneg xhu _g.p_s2,
    mul_nonneg xvl _r.p_tl,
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
    mul_nonneg _r.p_R xb25,
    mul_nonneg _r.p_N xs25_266,
    mul_nonneg _r.p_N xb25,
    mul_nonneg _r.p_Nl xs25_266,
    mul_nonneg _r.p_Nl xb25,
    mul_nonneg _r.p_tl xs25_266,
    mul_nonneg _r.p_tl xb25,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs25_266 xs25_266,
    mul_nonneg xb25 xb25,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x18
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 13/48 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_71 : 0 ≤ s-(d+((2*(h-d)+1/8)+(3*(h+d)-1))/2) := by
    linarith only [hs,valv22,valw71]
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb22 : 0 ≤ s-d-((2*(h-d)+1/8)+(3/2-4*d))/2 := by
    linarith only [hs,valv22,mid]
  have billk := _o.outer
  linarith only [mul_nonneg xhu _r.p_tv,
    mul_nonneg xhu xh11,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xs22_71,
    _r.p_N,
    _p.p_ar,
    xb22,
    mul_nonneg _r.p_d2 xb22,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_71,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs22_71,
    mul_nonneg _r.p_l xb22,
    mul_nonneg _r.p_m xh11,
    mul_nonneg _r.p_m xb22,
    mul_nonneg _r.p_N xs22_71,
    mul_nonneg _r.p_Nl xb22,
    mul_nonneg _r.p_tl xs22_71,
    mul_nonneg _r.p_tl xb22,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _g.p_s2 xb22,
    mul_nonneg _r.p_zless xb22,
    _r.failed,
    billk,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

end Frankl.NearQuarter
