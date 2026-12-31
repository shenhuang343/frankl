module

public import Frankl.ThirtyOneLines

/-!
# Intermediate maximum and first interval, part 1
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay11x1
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 1/4 ≤ d) (_du : d ≤ 13/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_71 : 0 ≤ s-(d+((5*(h-d))+(3*(h+d)-1))/2) := by
    linarith only [hs,valv64,valw71]
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb64 : 0 ≤ s-d-((5*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv64,mid]
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _g.p_s2,
    mul_nonneg xvu _side,
    mul_nonneg xwu _r.p_s0,
    mul_nonneg xwu _g.p_s2,
    mul_nonneg xwu _side,
    xd1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs64_71,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xb64,
    mul_nonneg _r.p_m _r.p_e,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_N xs64_71,
    mul_nonneg _r.p_Nl xs64_71,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs64_71,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _r.p_e xs64_71,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb _g.p_s2,
    mul_nonneg _p.p_sb xs64_71,
    mul_nonneg _p.p_sb xb64,
    mul_nonneg _r.p_zless xs64_71,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.second,
    _g.pairs]

set_option maxHeartbeats 5000000 in
lemma pay11x2
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 1/4 ≤ d) (_du : d ≤ 13/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_71 : 0 ≤ s-(d+((5*(h-d))+(3*(h+d)-1))/2) := by
    linarith only [hs,valv64,valw71]
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb64 : 0 ≤ s-d-((5*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv64,mid]
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xvu _r.p_s0,
    mul_nonneg xwu _p.p_sb,
    mul_nonneg xwu _g.p_s2,
    xd1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs64_71,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xb64,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _r.p_e,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_N xs64_71,
    mul_nonneg _r.p_Nl xs64_71,
    mul_nonneg _side _r.p_e,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side _g.p_s2,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _r.p_e xs64_71,
    mul_nonneg _ee xb64,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xs64_71,
    mul_nonneg _g.p_s2 xs64_71,
    mul_nonneg xs64_71 xs64_71,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.second,
    _g.pairs]

set_option maxHeartbeats 5000000 in
lemma pay11x3
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 13/48 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 1/4 ≤ d) (_du : d ≤ 7/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_102 : 0 ≤ s-(d+((5*(h-d))+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv64,valw102]
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_40 : 0 ≤ s-(d+((5*(h-d))+(5/8))/2) := by
    linarith only [hs,valv64,valw40]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  have valh74 := line74 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh74 := sub_nonneg.mpr valh74
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xhu xhu,
    mul_nonneg xhu _ee,
    mul_nonneg xhu xs64_102,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xwl _r.p_tv,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs64_40,
    mul_nonneg xd1 _r.p_l,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs64_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs64_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_Nl xs64_40,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xh11,
    mul_nonneg _r.p_tl xh74,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs64_40,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_zless xs64_40,
    mul_nonneg xs64_102 xs64_102,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc]

set_option maxHeartbeats 5000000 in
lemma pay11x4
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 31/48) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwu := sub_nonneg.mpr _wu
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_40 : 0 ≤ s-(d+((4*(h-d))+(5/8))/2) := by
    linarith only [hs,valv25,valw40]
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_1 : 0 ≤ s-(d+((4*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv25,valw1]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhl xwl,
    mul_nonneg xhl xd1,
    mul_nonneg xhl _ee,
    mul_nonneg xwl _ee,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    xh19,
    xs25_40,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs25_40,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs25_40,
    mul_nonneg _r.p_N xs25_1,
    mul_nonneg _r.p_Nl xs25_40,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xh19,
    mul_nonneg _ee _side,
    mul_nonneg _ee xh19,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs25_40,
    mul_nonneg _g.p_s2 _g.p_s2,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay11x5
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 31/48) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xdu := sub_nonneg.mpr _du
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_40 : 0 ≤ s-(d+((4*(h-d))+(5/8))/2) := by
    linarith only [hs,valv25,valw40]
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_1 : 0 ≤ s-(d+((4*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv25,valw1]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xhl xd1,
    mul_nonneg xhl _ee,
    mul_nonneg xdu _p.p_sb,
    mul_nonneg xwl _ee,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs25_40,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xh19,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xh6,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs25_1,
    mul_nonneg _r.p_Nl xs25_40,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side _g.p_s2,
    mul_nonneg _side xh19,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee xh19,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs25_1,
    mul_nonneg _g.p_s2 xs25_40,
    mul_nonneg xs25_1 xs25_40,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    reflect,
    billc]

set_option maxHeartbeats 5000000 in
lemma pay11x6
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_21 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw21]
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_40 : 0 ≤ s-(d+((3*(h-d))+(5/8))/2) := by
    linarith only [hs,valv2,valw40]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhl xd1,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_N,
    xh4,
    xs2_21,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs2_21,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs2_40,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs2_21,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xh4,
    mul_nonneg _r.p_R xs2_21,
    mul_nonneg _r.p_N xs2_40,
    mul_nonneg _r.p_Nl xs2_40,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xh4,
    mul_nonneg _ee _side,
    mul_nonneg _ee xh4,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs2_40,
    mul_nonneg _g.p_s2 xs2_40,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect]

end Frankl.NearQuarter
