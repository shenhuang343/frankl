module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and first interval, part 3
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay01x13
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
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
  have xwu := sub_nonneg.mpr _wu
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb64 : 0 ≤ s-d-((5*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv64,mid]
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xvl xs64_71,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _side,
    mul_nonneg xwu xb64,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs64_71,
    mul_nonneg _r.p_d3 xs64_71,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb64,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs64_71,
    mul_nonneg _r.p_m _r.p_e,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_N xs64_71,
    mul_nonneg _r.p_Nl xs64_71,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs64_71,
    mul_nonneg _r.p_tl xb64,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _ee _side,
    mul_nonneg _ee xb64,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh11,
    mul_nonneg _p.p_sb xs64_71,
    mul_nonneg _p.p_sb xb64,
    mul_nonneg _g.p_s2 xs64_71,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.second,
    _g.pairs]

set_option maxHeartbeats 5000000 in
lemma pay01x14
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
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
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xvl xs64_71,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xvu _g.p_s2,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs64_71,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb64,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs64_71,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_N xs64_71,
    mul_nonneg _r.p_Nl xs64_71,
    mul_nonneg _side _r.p_e,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side _g.p_s2,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _ee xb64,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xs64_71,
    mul_nonneg _g.p_s2 xs64_71,
    mul_nonneg _r.p_zless xs64_71,
    mul_nonneg _r.p_zless xb64,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.second,
    _g.pairs]

set_option maxHeartbeats 5000000 in
lemma pay01x15
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 13/48 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 7/32 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 25/48) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw266 := line266 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_266 : 0 ≤ s-(d+((2*(h-d)+1/8)+(4*(h+d)-3/2))/2) := by
    linarith only [hs,valv22,valw266]
  have xwu := sub_nonneg.mpr _wu
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb22 : 0 ≤ s-d-((2*(h-d)+1/8)+(3/2-4*d))/2 := by
    linarith only [hs,valv22,mid]
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [xdu,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _ee,
    mul_nonneg xvu xs22_266,
    mul_nonneg xwu _ee,
    mul_nonneg xwu xh11,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xb22,
    mul_nonneg _r.p_d2 xb22,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_266,
    mul_nonneg _r.p_ml xs22_266,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_R xb22,
    mul_nonneg _r.p_N xs22_266,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs22_266,
    mul_nonneg _r.p_tl xb22,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _g.p_s2 xb22,
    mul_nonneg _r.p_zbase xs22_266,
    mul_nonneg _r.p_zless xb22,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc]

set_option maxHeartbeats 5000000 in
lemma pay01x16
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 9/32 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 5/24 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 49/96) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb25 : 0 ≤ s-d-((4*(h-d))+(5/8))/2 := by
    linarith only [hs,valv25,mid]
  have valw447 := line447 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_447 : 0 ≤ s-(d+((4*(h-d))+(5*(h+d)-2))/2) := by
    linarith only [hs,valv25,valw447]
  linarith only [xdu,
    mul_nonneg xdu _r.p_s1,
    xvl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xvl _r.p_zless,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xb25,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb25,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_R xb25,
    mul_nonneg _r.p_N xs25_447,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xb25,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _ee,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xs25_447,
    mul_nonneg _p.p_sb xb25,
    mul_nonneg xs25_447 xs25_447,
    mul_nonneg xb25 xb25,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.second]

set_option maxHeartbeats 5000000 in
lemma pay01x17
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 9/32 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 7/32 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 7/96)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 25/48) : False := by
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb25 : 0 ≤ s-d-((4*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv25,mid]
  have valw266 := line266 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_266 : 0 ≤ s-(d+((4*(h-d))+(4*(h+d)-3/2))/2) := by
    linarith only [hs,valv25,valw266]
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _r.p_e,
    mul_nonneg xvl _g.p_s2,
    _r.p_N,
    xb25,
    mul_nonneg _r.p_s0 xb25,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_266,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs25_266,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_z xb25,
    mul_nonneg _r.p_R xs25_266,
    mul_nonneg _r.p_N xs25_266,
    mul_nonneg _r.p_Nu xb25,
    mul_nonneg _r.p_Nl xb25,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs25_266,
    mul_nonneg _r.p_tl xb25,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xs25_266,
    mul_nonneg _r.p_e xb25,
    mul_nonneg _ee xs25_266,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _g.p_s2 xb25,
    mul_nonneg xs25_266 xs25_266,
    mul_nonneg xs25_266 xb25,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc]

set_option maxHeartbeats 5000000 in
lemma pay01x18
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 13/48 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_71 : 0 ≤ s-(d+((2*(h-d)+1/8)+(3*(h+d)-1))/2) := by
    linarith only [hs,valv22,valw71]
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb22 : 0 ≤ s-d-((2*(h-d)+1/8)+(3/2-4*d))/2 := by
    linarith only [hs,valv22,mid]
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  linarith only [mul_nonneg xhu xvu,
    mul_nonneg xvl _ee,
    mul_nonneg xvu xvu,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs22_71,
    xb22,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs22_71,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs22_71,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_N xs22_71,
    mul_nonneg _r.p_Nl xb22,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _ee,
    mul_nonneg _ee _side,
    mul_nonneg _ee _r.p_zless,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_zless xb22,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    mul_nonneg _ee _r.p_um,
    _g.second]

end Frankl.NearQuarter
