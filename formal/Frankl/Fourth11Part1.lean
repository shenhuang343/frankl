module

public import Frankl.FourthLines

/-!
# Intermediate maximum and first interval, part 1
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell11x1
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_1 : 0 ≤ s-(d+((4*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv25,valw1]
  have xwu := sub_nonneg.mpr _wu
  linarith only [mul_nonneg xhu _r.p_l,
    mul_nonneg xhu _p.p_b,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl _r.p_um,
    mul_nonneg xdu _r.p_l,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xvl xvl,
    mul_nonneg xvu _r.p_m,
    mul_nonneg xvu xs25_1,
    mul_nonneg xwu xs25_1,
    _r.p_l,
    _r.p_N,
    mul_nonneg _r.p_hmax _p.p_br,
    mul_nonneg _r.p_d3 _p.p_br,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_m _r.p_R,
    mul_nonneg _r.p_m _r.p_Nu,
    mul_nonneg _r.p_N _p.p_bz,
    mul_nonneg _r.p_Nu _p.p_br,
    mul_nonneg _p.p_a xs25_1,
    mul_nonneg _p.p_az xs25_1,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _p.p_br,
    mul_nonneg _p.p_ar xs25_1,
    mul_nonneg _p.p_b _p.p_b,
    mul_nonneg _p.p_b _p.p_br,
    mul_nonneg _p.p_br _p.p_ab,
    mul_nonneg _p.p_br _s2,
    mul_nonneg _p.p_br xs25_1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell11x2
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 17/24) : False := by
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_40 : 0 ≤ s-(d+((3*(h-d))+(5/8))/2) := by
    linarith only [hs,valv2,valw40]
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy1 := line1 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [_r.p_ml,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xs2_40,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_m,
    mul_nonneg _r.p_d1 _r.p_tv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 _p.p_sb,
    mul_nonneg _r.p_d1 xs2_40,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs2_40,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N _s2,
    mul_nonneg _r.p_N xs2_40,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _s2 _s2,
    mul_nonneg _s2 xh4,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy1,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell11x3
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv38 := line38 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs38_21 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv38,valw21]
  linarith only [mul_nonneg xhl xvl,
    mul_nonneg xhl xwl,
    mul_nonneg xwl xwl,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xs38_21,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 _r.p_joint,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell11x4
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv7,valw15]
  linarith only [mul_nonneg xhu xh52,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xh52,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu _s2,
    _r.p_N,
    _p.p_sb,
    _p.p_bz,
    xs7_15,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tv,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_joint,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_bz,
    mul_nonneg _r.p_ml xs7_15,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br _s2,
    mul_nonneg _p.p_br xs7_15,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell11x5
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  linarith only [mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    xwl,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_Nu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_joint,
    _r.p_N,
    _p.p_sb,
    _p.p_bz,
    xs7_3,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _p.p_br,
    mul_nonneg _r.p_d1 _r.p_joint,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs7_3,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_ul _p.p_sb,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xh52,
    mul_nonneg _p.p_br xs7_3,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell11x6
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_17 : 0 ≤ s-(d+((1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv3,valw17]
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs7_17 : 0 ≤ s-(d+(((h-d)+1/4)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv7,valw17]
  linarith only [mul_nonneg xhl _r.p_ml,
    mul_nonneg xhl xh102,
    mul_nonneg xwl _r.p_ml,
    mul_nonneg xwl _p.p_br,
    _r.p_N,
    _p.p_sb,
    _p.p_bz,
    xs3_17,
    xs7_17,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tv,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _p.p_sb,
    mul_nonneg _r.p_d1 _p.p_br,
    mul_nonneg _r.p_d1 _s2,
    mul_nonneg _r.p_d1 _r.p_joint,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_bz,
    mul_nonneg _r.p_s1 xs3_17,
    mul_nonneg _r.p_ml xs3_17,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xs3_17,
    mul_nonneg xh102 xs3_17,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

end Frankl.QuarterFC
