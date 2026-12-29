module

public import Frankl.FourthLines

/-!
# Large maximum and second interval, part 5
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell22x25
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 19/48 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 3/8 ≤ d) (_du : d ≤ 19/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 37/48 ≤ h+d) (_wu : h+d ≤ 19/24) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have valh69 := line69 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh69 := sub_nonneg.mpr valh69
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw213 := line213 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_213 : 0 ≤ s-(d+((5*(h-d))+((h+d)-1/4))/2) := by
    linarith only [hs,valv64,valw213]
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu xh69,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sb,
    mul_nonneg xwu xs64_213,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs64_213,
    mul_nonneg _r.p_tl xh69,
    mul_nonneg _r.p_tl xs64_213,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs64_213,
    mul_nonneg xs64_213 xs64_213,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x26
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 19/48 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 3/8 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 19/24 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have valh69 := line69 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh69 := sub_nonneg.mpr valh69
  have xwl := sub_nonneg.mpr _wl
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_3 : 0 ≤ s-(d+((5*(h-d))+(1/2))/2) := by
    linarith only [hs,valv64,valw3]
  have valw54 := line54 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_54 : 0 ≤ s-(d+((5*(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv64,valw54]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu xh69,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_m xh9,
    mul_nonneg _r.p_N xs64_3,
    mul_nonneg _r.p_Nl xs64_3,
    mul_nonneg _r.p_tl xh9,
    mul_nonneg _r.p_tl xh69,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv xs64_54,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh9,
    mul_nonneg _p.p_sb xh69,
    mul_nonneg _r.p_joint xs64_54,
    mul_nonneg xh9 xs64_3,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x27
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_3 : 0 ≤ s-(d+((3*(h-d))+(1/2))/2) := by
    linarith only [hs,valv2,valw3]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have j0 := _g.slice
  unfold nextScale at j0
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy15 := line15 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl xdl,
    mul_nonneg xhl xwl,
    mul_nonneg xhl _r.p_tl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    _r.p_um,
    xs2_3,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 xs2_3,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh52,
    mul_nonneg _r.p_ml xs2_3,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs2_3,
    mul_nonneg _r.p_Nl xs2_3,
    mul_nonneg _r.p_tl xs2_3,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0,
    valy15,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell22x28
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_17 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw17]
  have j0 := _g.slice
  unfold nextScale at j0
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy3 := line3 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu xdu,
    mul_nonneg xhu _r.p_l,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdu xvu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu _p.p_bz,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwl xwl,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    _r.p_N,
    _r.p_um,
    _p.p_br,
    mul_nonneg _r.p_d1 _p.p_br,
    mul_nonneg _r.p_d1 xs2_10,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _r.p_ml xs2_17,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs2_17,
    mul_nonneg _r.p_tl xs2_10,
    mul_nonneg _r.p_ul _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xs2_10,
    mul_nonneg _r.p_joint xs2_10,
    mul_nonneg xs2_10 xs2_17,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0,
    valy3,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell22x29
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/12 ≤ d) (_du : d ≤ 11/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_17 : 0 ≤ s-(d+((4*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv25,valw17]
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_10 : 0 ≤ s-(d+((4*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv25,valw10]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xvu xh52,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwu xs25_17,
    _r.p_l,
    _r.p_N,
    _p.p_sb,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 xs25_10,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_ml xs25_17,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_z xh52,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs25_17,
    mul_nonneg _r.p_tl xh52,
    mul_nonneg _r.p_tl xs25_17,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv xs25_10,
    _r.failed,
    j0,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell22x30
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_53 : 0 ≤ s-(d+((4*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv25,valw53]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhu _r.p_s0,
    mul_nonneg xhu _r.p_N,
    mul_nonneg xhu _p.p_b,
    mul_nonneg xhu _p.p_ab,
    mul_nonneg xdu xvu,
    mul_nonneg xdu _r.p_um,
    mul_nonneg xdu _p.p_br,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _p.p_az,
    mul_nonneg xvl _p.p_b,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xvl _p.p_ab,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _p.p_az,
    _r.p_N,
    mul_nonneg _r.p_hmin _p.p_sb,
    mul_nonneg _r.p_s0 _r.p_um,
    mul_nonneg _r.p_R xs25_53,
    mul_nonneg _r.p_tl xs25_53,
    mul_nonneg _r.p_tu _p.p_az,
    mul_nonneg _r.p_tu _p.p_ar,
    mul_nonneg _r.p_tu _p.p_b,
    mul_nonneg _r.p_tu _p.p_ab,
    mul_nonneg _r.p_uv _p.p_a,
    mul_nonneg _r.p_uv _p.p_ar,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _r.p_uv _p.p_b,
    mul_nonneg _r.p_uv _p.p_bz,
    mul_nonneg _p.p_sb _r.p_joint,
    mul_nonneg _r.p_joint xs25_53,
    _r.failed,
    j0,
    _r.raised,
    _r.lowF]

end Frankl.QuarterFC
