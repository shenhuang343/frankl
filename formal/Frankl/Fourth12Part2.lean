module

public import Frankl.FourthLines

/-!
# Intermediate maximum and second interval, part 2
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell12x7
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  linarith only [mul_nonneg xhl _p.p_ar,
    mul_nonneg xhu _r.p_l,
    mul_nonneg xhu _r.p_um,
    mul_nonneg xhu _p.p_sa,
    mul_nonneg xhu xs3_3,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _p.p_ar,
    mul_nonneg xdl _p.p_b,
    mul_nonneg xdl _p.p_br,
    mul_nonneg xdu _r.p_N,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xvl _p.p_ar,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _p.p_br,
    mul_nonneg xwl _p.p_ab,
    mul_nonneg xwl _r.p_joint,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_ml xs3_3,
    mul_nonneg _r.p_m _p.p_az,
    mul_nonneg _r.p_m _p.p_ar,
    mul_nonneg _r.p_R xs3_3,
    mul_nonneg _r.p_N _r.p_tl,
    mul_nonneg _r.p_N _r.p_tv,
    mul_nonneg _r.p_N _p.p_b,
    mul_nonneg _r.p_N _p.p_bz,
    mul_nonneg _p.p_az _p.p_b,
    mul_nonneg _p.p_az _p.p_bz,
    mul_nonneg _p.p_az _p.p_ab,
    mul_nonneg _p.p_ar _p.p_ar,
    mul_nonneg _p.p_br xs3_3,
    mul_nonneg _p.p_ab xs3_3,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell12x8
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_17 : 0 ≤ s-(d+((1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv3,valw17]
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs7_17 : 0 ≤ s-(d+(((h-d)+1/4)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv7,valw17]
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs6_17 : 0 ≤ s-(d+((2*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv6,valw17]
  linarith only [mul_nonneg xhl xhu,
    mul_nonneg xhl _r.p_ml,
    mul_nonneg xhl _p.p_br,
    mul_nonneg xhl _p.p_ab,
    mul_nonneg xhu _r.p_N,
    mul_nonneg xhu _p.p_az,
    mul_nonneg xhu xs3_17,
    mul_nonneg xdl xdu,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl _r.p_um,
    mul_nonneg xdl _r.p_joint,
    mul_nonneg xvl _p.p_ar,
    mul_nonneg xwu _p.p_az,
    mul_nonneg _r.p_s1 _p.p_az,
    mul_nonneg _r.p_ml xs3_17,
    mul_nonneg _r.p_N _p.p_a,
    mul_nonneg _r.p_N _p.p_ar,
    mul_nonneg _r.p_N _p.p_b,
    mul_nonneg _r.p_N _p.p_bz,
    mul_nonneg _p.p_az _p.p_az,
    mul_nonneg _p.p_az _p.p_b,
    mul_nonneg _p.p_az _p.p_br,
    mul_nonneg _p.p_az _p.p_ab,
    mul_nonneg _p.p_ar _s2,
    mul_nonneg _p.p_ar xs3_17,
    mul_nonneg _p.p_b xs3_17,
    mul_nonneg _p.p_br xs7_17,
    mul_nonneg _p.p_ab xs3_17,
    mul_nonneg _p.p_ab xs6_17,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell12x9
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_10 : 0 ≤ s-(d+(((h-d)+1/4)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv9,valw10]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy1 := line1 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _p.p_ar,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xvl _p.p_sa,
    _r.p_N,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 _r.p_joint,
    mul_nonneg _r.p_d1 xs9_10,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _p.p_ar,
    mul_nonneg _r.p_s1 xs9_10,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_R _p.p_sa,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_tl _p.p_sa,
    mul_nonneg _r.p_ul _p.p_sa,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa _s2,
    mul_nonneg _p.p_sa xs9_10,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _s2 _s2,
    mul_nonneg _r.p_joint xs9_10,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy1,
    hz]

end Frankl.QuarterFC
