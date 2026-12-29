module

public import Frankl.FourthLines

/-!
# Intermediate maximum and second interval, part 1
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell12x1
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_1 : 0 ≤ s-(d+((4*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv25,valw1]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  linarith only [_r.p_m,
    _r.p_N,
    _r.p_tv,
    _p.p_sa,
    xs25_1,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_tv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 xs25_1,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_s1 xs25_1,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xh6,
    mul_nonneg _r.p_R _s2,
    mul_nonneg _r.p_N _s2,
    mul_nonneg _r.p_N xs25_1,
    mul_nonneg _r.p_Nl xs25_1,
    mul_nonneg _r.p_tl _s2,
    mul_nonneg _r.p_tu _p.p_sa,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _s2 _s2,
    mul_nonneg xs25_1 xs25_1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell12x2
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 17/24) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_40 : 0 ≤ s-(d+((3*(h-d))+(5/8))/2) := by
    linarith only [hs,valv2,valw40]
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_21 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw21]
  linarith only [mul_nonneg xhu xhu,
    mul_nonneg xhu _r.p_tu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu _s2,
    mul_nonneg xdu xh4,
    mul_nonneg xvu _r.p_tu,
    _r.p_m,
    _r.p_N,
    _r.p_tv,
    mul_nonneg _r.p_d1 _r.p_m,
    mul_nonneg _r.p_d1 _r.p_tv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 xs2_40,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs2_40,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_R xs2_40,
    mul_nonneg _r.p_N _s2,
    mul_nonneg _r.p_N xs2_40,
    mul_nonneg _r.p_tl xs2_40,
    mul_nonneg _r.p_tv _p.p_sa,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs2_21 xs2_40,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell12x3
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv38 := line38 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs38_21 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv38,valw21]
  linarith only [mul_nonneg xhl xhl,
    mul_nonneg xhl _p.p_sa,
    mul_nonneg xhu xdu,
    mul_nonneg xdu xwu,
    mul_nonneg xdu _r.p_Nl,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xvu _p.p_ar,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    xs38_21,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sb,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_m _s2,
    mul_nonneg _r.p_N xs38_21,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_a xs38_21,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell12x4
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 15/32)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_15 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv26,valw15]
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sb,
    mul_nonneg xwu _s2,
    _r.p_l,
    _r.p_N,
    xs26_15,
    mul_nonneg _r.p_d1 _r.p_N,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 xs26_15,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs26_15,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell12x5
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/4 ≤ d) (_du : d ≤ 9/32)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  have xwu := sub_nonneg.mpr _wu
  linarith only [mul_nonneg xhu _p.p_sa,
    mul_nonneg xdl xvl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_um,
    mul_nonneg xdl _p.p_ar,
    mul_nonneg xdl _p.p_b,
    mul_nonneg xdl _p.p_br,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xvl _p.p_ar,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _p.p_br,
    mul_nonneg xvu xs3_15,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _p.p_az,
    mul_nonneg xwu _s2,
    mul_nonneg xwu xs3_15,
    mul_nonneg _r.p_hmax _r.p_N,
    mul_nonneg _r.p_ml _p.p_az,
    mul_nonneg _r.p_ml xs3_15,
    mul_nonneg _r.p_l _p.p_az,
    mul_nonneg _r.p_R xs3_15,
    mul_nonneg _r.p_N _p.p_az,
    mul_nonneg _r.p_N _p.p_ar,
    mul_nonneg _r.p_N _p.p_b,
    mul_nonneg _r.p_N _p.p_ab,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_b,
    mul_nonneg _p.p_az _p.p_br,
    mul_nonneg _p.p_ar _s2,
    mul_nonneg _p.p_ab xs3_15,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell12x6
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 7/24 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_3 : 0 ≤ s-(d+((3*(h-d))+(1/2))/2) := by
    linarith only [hs,valv2,valw3]
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  linarith only [mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_um,
    mul_nonneg xwl _r.p_Nu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _p.p_sb,
    mul_nonneg xwl _r.p_joint,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xs2_3,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 xs7_3,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xs2_3,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs2_3,
    mul_nonneg _r.p_Nl xs7_3,
    mul_nonneg _r.p_tl xs7_3,
    mul_nonneg _r.p_tv xs2_3,
    mul_nonneg _r.p_ul xs7_3,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _s2 xs2_3,
    mul_nonneg _r.p_joint xs2_3,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

end Frankl.QuarterFC
