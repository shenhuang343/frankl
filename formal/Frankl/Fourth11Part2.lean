module

public import Frankl.FourthLines

/-!
# Intermediate maximum and first interval, part 2
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell11x7
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_10 : 0 ≤ s-(d+((2*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv6,valw10]
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xvl _r.p_s1,
    _r.p_N,
    _r.p_tu,
    _p.p_sb,
    _p.p_br,
    xs6_10,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 _p.p_sb,
    mul_nonneg _r.p_d1 _r.p_joint,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 xh21,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_tl _s2,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv xs6_10,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_bz _s2,
    mul_nonneg _p.p_br xh1,
    mul_nonneg _p.p_br xs6_10,
    mul_nonneg _s2 xh1,
    mul_nonneg _s2 xs6_10,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell11x8
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 7/24)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_10 : 0 ≤ s-(d+((1-(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv4,valw10]
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_17 : 0 ≤ s-(d+((1-(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv4,valw17]
  linarith only [xhu,
    xvu,
    mul_nonneg xvu _r.p_d2,
    mul_nonneg xvu _p.p_br,
    mul_nonneg xvu _s2,
    mul_nonneg xvu xs4_10,
    _r.p_ml,
    _r.p_N,
    _p.p_bz,
    xs4_17,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_joint,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s0 xs4_17,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs4_10,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xs4_17,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell11x9
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 7/24)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 7/8 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_45 : 0 ≤ s-(d+((1-(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv4,valw45]
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs9_45 : 0 ≤ s-(d+(((h-d)+1/4)+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv9,valw45]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have valv19 := line19 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs19_45 : 0 ≤ s-(d+((5/8)+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv19,valw45]
  linarith only [mul_nonneg xvl _r.p_d1,
    _r.p_ml,
    _r.p_N,
    _p.p_bz,
    xs4_45,
    xs9_45,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _p.p_sb,
    mul_nonneg _r.p_d1 _r.p_joint,
    mul_nonneg _r.p_d2 _r.p_s1,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_ul,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _s2,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xh1,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xh1,
    mul_nonneg _p.p_br xs19_45,
    mul_nonneg _s2 xs9_45,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell11x10
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 7/24 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_53 : 0 ≤ s-(d+((1-(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv4,valw53]
  linarith only [mul_nonneg xvl xvu,
    mul_nonneg xvu _s2,
    _r.p_s1,
    _r.p_N,
    xh1,
    xs4_53,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 _p.p_br,
    mul_nonneg _r.p_d1 _r.p_joint,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_ul,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs4_53,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_bz _s2,
    mul_nonneg _s2 xh1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

end Frankl.QuarterFC
