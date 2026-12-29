module

public import Frankl.FourthLines

/-!
# Large maximum and first interval, part 1
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell21x1
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 17/24) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_40 : 0 ≤ s-(d+((5*(h-d))+(5/8))/2) := by
    linarith only [hs,valv64,valw40]
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_15 : 0 ≤ s-(d+((5*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv64,valw15]
  have j0 := _g.slice
  unfold firstScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    _p.p_sb,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_m,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 xh4,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs64_40,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tl xh4,
    mul_nonneg _r.p_tl xs64_40,
    mul_nonneg _r.p_tu xs64_15,
    mul_nonneg _r.p_tv xs64_15,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_joint xs64_15,
    mul_nonneg xs64_15 xs64_15,
    mul_nonneg xs64_40 xs64_40,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell21x2
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 17/48 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_32 : 0 ≤ s-(d+((5*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv64,valw32]
  have j0 := _g.slice
  unfold firstScale at j0
  linarith only [mul_nonneg xhu xvu,
    mul_nonneg xhu _r.p_ul,
    mul_nonneg xhu _p.p_b,
    mul_nonneg xhu _p.p_bz,
    mul_nonneg xhu _p.p_ab,
    mul_nonneg xhu _r.p_joint,
    mul_nonneg xdu _r.p_uv,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_tu,
    mul_nonneg xvl _r.p_um,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvl _p.p_b,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xvl _p.p_ab,
    mul_nonneg xvu _r.p_ml,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_N,
    mul_nonneg xwu _p.p_ar,
    _r.p_N,
    mul_nonneg _r.p_hmin _r.p_l,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _r.p_tv,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_tl xs64_32,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv _p.p_ar,
    mul_nonneg _r.p_tv _p.p_b,
    mul_nonneg _r.p_tv _p.p_ab,
    mul_nonneg _r.p_uv _p.p_az,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _r.p_uv _p.p_b,
    mul_nonneg _r.p_uv _p.p_br,
    mul_nonneg _r.p_uv _p.p_ab,
    mul_nonneg _p.p_sb _r.p_joint,
    mul_nonneg _r.p_joint xs64_32,
    _r.failed,
    j0,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell21x3
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_32 : 0 ≤ s-(d+((4*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv25,valw32]
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have j0 := _g.slice
  unfold firstScale at j0
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy15 := line15 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu xwu,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    _p.p_sb,
    mul_nonneg _r.p_d1 _r.p_m,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs25_32,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_tl xh9,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tu xs25_32,
    mul_nonneg _r.p_tv _p.p_sb,
    mul_nonneg _r.p_tv xs25_32,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _r.p_joint xs25_32,
    _r.failed,
    j0,
    _r.raised,
    _r.lowF,
    valy15,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell21x4
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_3 : 0 ≤ s-(d+((4*(h-d))+(1/2))/2) := by
    linarith only [hs,valv25,valw3]
  have j0 := _g.slice
  unfold firstScale at j0
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy15 := line15 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl _r.p_Nu,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_joint,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    _p.p_sb,
    xs25_3,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_m,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs25_3,
    mul_nonneg _r.p_N xs25_3,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv _p.p_sb,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _r.p_joint xs25_3,
    _r.failed,
    j0,
    _r.raised,
    valy15,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell21x5
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_3 : 0 ≤ s-(d+((3*(h-d))+(1/2))/2) := by
    linarith only [hs,valv2,valw3]
  linarith only [xhl,
    xwl,
    _p.p_sb,
    xs2_3]

set_option maxHeartbeats 4000000 in
lemma cell21x6
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwu := sub_nonneg.mpr _wu
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have j0 := _g.slice
  unfold firstScale at j0
  linarith only [mul_nonneg xhu _r.p_Nl,
    mul_nonneg xwu _r.p_s0,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu xh52,
    _r.p_N,
    _r.p_tu,
    xs2_10,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 xs2_10,
    mul_nonneg _r.p_s0 _r.p_s0,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xh52,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs2_10,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv xs2_10,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _r.p_joint,
    mul_nonneg _r.p_joint xh52,
    mul_nonneg _r.p_joint xs2_10,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

end Frankl.QuarterFC
