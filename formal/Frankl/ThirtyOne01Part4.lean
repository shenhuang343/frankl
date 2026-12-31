module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and first interval, part 4
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay01x19
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 13/48 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb22 : 0 ≤ s-d-((2*(h-d)+1/8)+(3/2-4*d))/2 := by
    linarith only [hs,valv22,mid]
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_71 : 0 ≤ s-(d+((2*(h-d)+1/8)+(3*(h+d)-1))/2) := by
    linarith only [hs,valv22,valw71]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xhu xhu,
    mul_nonneg xhu _p.p_sb,
    mul_nonneg xvl _side,
    mul_nonneg xvl _ee,
    mul_nonneg xwl xb22,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs22_71,
    xb22,
    mul_nonneg xd0 xb22,
    mul_nonneg _r.p_d2 xs22_71,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs22_71,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs22_71,
    mul_nonneg _r.p_N xs22_71,
    mul_nonneg _r.p_Nl xb22,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xs22_71,
    mul_nonneg _side xb22,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _ee,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_zless xs22_71,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc,
    _g.second]

set_option maxHeartbeats 5000000 in
lemma pay01x20
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 29/96)
    (_dl : 5/24 ≤ d) (_du : d ≤ 7/32)
    (_vl : 7/96 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 25/48) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv113 := line113 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb113 : 0 ≤ s-d-((2*(h-d)+5/32)+(5/8))/2 := by
    linarith only [hs,valv113,mid]
  linarith only [xdu,
    xvl,
    _ee,
    _p.p_sb,
    xb113]

set_option maxHeartbeats 5000000 in
lemma pay01x21
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 29/96)
    (_dl : 7/32 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 49/96 ≤ h+d) (_wu : h+d ≤ 25/48) : False := by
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
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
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
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs25_266,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _ee,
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
    mul_nonneg _ee xs25_266,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh19,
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
lemma pay01x22
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 7/32 ≤ d) (_du : d ≤ 11/48)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_111 : 0 ≤ s-(d+((4*(h-d))+((h+d)+1/16))/2) := by
    linarith only [hs,valv25,valw111]
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb25 : 0 ≤ s-d-((4*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv25,mid]
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_71 : 0 ≤ s-(d+((4*(h-d))+(3*(h+d)-1))/2) := by
    linarith only [hs,valv25,valw71]
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xhl _r.p_e,
    xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xwl _r.p_s0,
    mul_nonneg xwl _r.p_l,
    mul_nonneg xwl _r.p_Nl,
    mul_nonneg xwl _g.p_s2,
    _r.p_m,
    _r.p_N,
    xs25_111,
    xb25,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_111,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_z xb25,
    mul_nonneg _r.p_N xs25_71,
    mul_nonneg _r.p_Nl xb25,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs25_111,
    mul_nonneg _r.p_tu xb25,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs25_71 xs25_71,
    mul_nonneg xb25 xb25,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc]

set_option maxHeartbeats 5000000 in
lemma pay01x23
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 9/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_111 : 0 ≤ s-(d+((4*(h-d))+((h+d)+1/16))/2) := by
    linarith only [hs,valv25,valw111]
  have xwl := sub_nonneg.mpr _wl
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs22_111 : 0 ≤ s-(d+((2*(h-d)+1/8)+((h+d)+1/16))/2) := by
    linarith only [hs,valv22,valw111]
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xhl _r.p_tl,
    mul_nonneg xhl _g.p_s2,
    mul_nonneg xdl _r.p_Nl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xvu xs25_111,
    mul_nonneg xwl xwl,
    mul_nonneg xwl _r.p_l,
    mul_nonneg xwl _p.p_sb,
    mul_nonneg xwl xh19,
    _r.p_m,
    _r.p_N,
    xs22_111,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_111,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs25_111,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_R xs22_111,
    mul_nonneg _r.p_N xs25_111,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs22_111,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee xs25_111,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh19,
    mul_nonneg _g.p_s2 xs22_111,
    mul_nonneg xs25_111 xs25_111,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc]

set_option maxHeartbeats 5000000 in
lemma pay01x24
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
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
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [xhl,
    mul_nonneg xhl _r.p_d3,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs25_40,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs25_40,
    mul_nonneg _r.p_s0 xs25_102,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs25_102,
    mul_nonneg _r.p_Nl xs25_40,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs25_102,
    mul_nonneg _r.p_tl xs25_111,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_zbase xs25_102,
    mul_nonneg xs25_40 xs25_102,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billc]

end Frankl.NearQuarter
