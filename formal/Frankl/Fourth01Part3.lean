module

public import Frankl.FourthLines

/-!
# Low maximum and first interval, part 3
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell01x13
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  have xwu := sub_nonneg.mpr _wu
  linarith only [mul_nonneg xdu _p.p_br,
    mul_nonneg xvl _r.p_d2,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _r.p_Nu,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu xs3_3,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _p.p_sb,
    _p.p_bz,
    xs3_3,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 _p.p_bz,
    mul_nonneg _r.p_s1 xs3_3,
    mul_nonneg _r.p_ml xs3_3,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_R xs3_3,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_br xs3_3,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell01x14
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_1 : 0 ≤ s-(d+((1-(h-d))+((h+d)))/2) := by
    linarith only [hs,valv4,valw1]
  linarith only [xdu,
    _p.p_sb,
    xs4_1]

set_option maxHeartbeats 4000000 in
lemma cell01x15
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  linarith only [mul_nonneg xhl xh102,
    xdu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvl _p.p_br,
    _r.p_N,
    _p.p_bz,
    xs3_3,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_bz,
    mul_nonneg _r.p_s1 xs3_15,
    mul_nonneg _r.p_ml xs3_15,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh102,
    mul_nonneg _p.p_bz xh102,
    mul_nonneg _p.p_br xs3_3,
    mul_nonneg _p.p_br xs3_15,
    mul_nonneg xh102 xs3_15,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell01x16
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_17 : 0 ≤ s-(d+((1-(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv4,valw17]
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_15 : 0 ≤ s-(d+((1-(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv4,valw15]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  linarith only [mul_nonneg xdu xvl,
    mul_nonneg xdu _p.p_br,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwu _p.p_br,
    _r.p_s1,
    _r.p_ml,
    _r.p_N,
    _p.p_sb,
    _p.p_bz,
    xs4_17,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xh21,
    mul_nonneg _r.p_s1 xs4_15,
    mul_nonneg _r.p_ml xh1,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_sa _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_bz xh1,
    mul_nonneg _p.p_br xs4_17,
    mul_nonneg xh1 xs4_17,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell01x17
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/2 ≤ h-d) (_vu : h-d ≤ 2/3)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv1 := line1 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs1_3 : 0 ≤ s-(d+(((h-d))+(1/2))/2) := by
    linarith only [hs,valv1,valw3]
  linarith only [xdu,
    xvl,
    _p.p_sb,
    xs1_3]

end Frankl.QuarterFC
