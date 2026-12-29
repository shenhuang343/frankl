module

public import Frankl.FourthLines

/-!
# Low maximum and first interval, part 2
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell01x7
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_102 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv22,valw102]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [_r.p_ml,
    _r.p_m,
    _r.p_N,
    xh19,
    xs22_102,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 xh19,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_102,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N _p.p_sb,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_Nl xs22_102,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xh19,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xs22_102,
    mul_nonneg xh6 xs22_102,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell01x8
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_40 : 0 ≤ s-(d+(((h-d)+1/4)+(5/8))/2) := by
    linarith only [hs,valv7,valw40]
  linarith only [mul_nonneg xvu xvu,
    xvu,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_s1,
    mul_nonneg xvu _r.p_Nl,
    xwu,
    mul_nonneg xwu _r.p_Nl,
    _r.p_m,
    _r.p_N,
    xs7_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs7_40,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell01x9
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_1 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)))/2) := by
    linarith only [hs,valv7,valw1]
  have xwu := sub_nonneg.mpr _wu
  linarith only [mul_nonneg xhu _r.p_Nl,
    xvl,
    mul_nonneg xvl _r.p_d2,
    mul_nonneg xvu xs7_1,
    mul_nonneg xwu xwu,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xs7_1,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs7_1,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs7_1,
    mul_nonneg _r.p_N xs7_1,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs7_1 xs7_1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell01x10
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_1 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)))/2) := by
    linarith only [hs,valv7,valw1]
  have xwu := sub_nonneg.mpr _wu
  linarith only [xhl,
    mul_nonneg xvl xvl,
    mul_nonneg xvu xs7_1,
    mul_nonneg xwu _r.p_Nl,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xs7_1,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _p.p_sb,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs7_1,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs7_1,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs7_1,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs7_1,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs7_1 xs7_1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell01x11
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_40 : 0 ≤ s-(d+(((h-d)+1/4)+(5/8))/2) := by
    linarith only [hs,valv7,valw40]
  linarith only [mul_nonneg xhl xvl,
    mul_nonneg xhl xwl,
    xdu,
    mul_nonneg xvl xvl,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xs7_40,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs7_40,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs7_40,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell01x12
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_21 : 0 ≤ s-(d+((1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv3,valw21]
  have xwu := sub_nonneg.mpr _wu
  linarith only [xdu,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xdu _p.p_br,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xvu xs3_21,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu _r.p_m,
    _r.p_N,
    _p.p_sb,
    _p.p_bz,
    xs3_21,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 xs3_21,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 _p.p_bz,
    mul_nonneg _r.p_s1 xs3_21,
    mul_nonneg _r.p_ml xs3_21,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_R xs3_21,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xs3_21,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

end Frankl.QuarterFC
