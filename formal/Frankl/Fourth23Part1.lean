module

public import Frankl.FourthLines

/-!
# Large maximum and third interval, part 1
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell23x1
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_3 : 0 ≤ s-(d+((3*(h-d))+(1/2))/2) := by
    linarith only [hs,valv2,valw3]
  have j0 := _g.slice
  linarith only [mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_Nl,
    mul_nonneg xvl _p.p_az,
    mul_nonneg xvl _sbonus,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu xh4,
    _r.p_l,
    _r.p_N,
    _r.p_um,
    _p.p_ar,
    xs2_3,
    mul_nonneg _r.p_d0 _p.p_ar,
    mul_nonneg _r.p_d0 xs2_3,
    mul_nonneg _r.p_d3 _p.p_sa,
    mul_nonneg _r.p_d3 _p.p_ar,
    mul_nonneg _r.p_d3 xs2_3,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_z xs2_3,
    mul_nonneg _r.p_Nl xs2_3,
    mul_nonneg _r.p_tu _p.p_sa,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv _p.p_sa,
    mul_nonneg _r.p_uv _p.p_sa,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _p.p_sa _r.p_joint,
    mul_nonneg _p.p_az xs2_3,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell23x2
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_17 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw17]
  have j0 := _g.slice
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy3 := line3 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xvu,
    mul_nonneg xdu _r.p_Nl,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xwl _p.p_ar,
    mul_nonneg xwu _r.p_ml,
    _r.p_N,
    _r.p_um,
    _p.p_sa,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 _p.p_ar,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_l _sbonus,
    mul_nonneg _r.p_m xs2_17,
    mul_nonneg _r.p_N xs2_17,
    mul_nonneg _r.p_Nl _p.p_sa,
    mul_nonneg _r.p_tu _p.p_sa,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_uv _p.p_sa,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _p.p_sa _p.p_ar,
    mul_nonneg _p.p_sa _r.p_joint,
    mul_nonneg _p.p_az xs2_17,
    mul_nonneg _p.p_ar _sbonus,
    mul_nonneg xs2_17 xs2_17,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0,
    valy3,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell23x3
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/12 ≤ d) (_du : d ≤ 11/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_10 : 0 ≤ s-(d+((4*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv25,valw10]
  have xwu := sub_nonneg.mpr _wu
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_17 : 0 ≤ s-(d+((4*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv25,valw17]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have j0 := _g.slice
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _r.p_Nl,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl xs25_10,
    mul_nonneg xwu xs25_17,
    _r.p_N,
    mul_nonneg _r.p_d1 _r.p_N,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_m,
    mul_nonneg _r.p_s0 xs25_17,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_ml xs25_17,
    mul_nonneg _r.p_z xs25_17,
    mul_nonneg _r.p_Nl xs25_17,
    mul_nonneg _r.p_tl xs25_17,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv xs25_10,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um xh52,
    mul_nonneg _r.p_um xs25_10,
    mul_nonneg _r.p_joint xs25_10,
    mul_nonneg _sbonus xh52,
    mul_nonneg xs25_10 xs25_10,
    _r.failed,
    j0,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell23x4
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/12 ≤ d) (_du : d ≤ 11/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh31 := line31 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh31 := sub_nonneg.mpr valh31
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_45 : 0 ≤ s-(d+((4*(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv25,valw45]
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_53 : 0 ≤ s-(d+((4*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv25,valw53]
  have j0 := _g.slice
  linarith only [mul_nonneg xhu xh31,
    mul_nonneg xdu _r.p_s0,
    mul_nonneg xdu _r.p_Nl,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu xs25_45,
    mul_nonneg xvl _p.p_ar,
    mul_nonneg xwl xwl,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu xs25_45,
    _r.p_N,
    _r.p_tu,
    _r.p_um,
    xs25_53,
    mul_nonneg _r.p_d0 _p.p_ar,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _p.p_ar,
    mul_nonneg _r.p_l _sbonus,
    mul_nonneg _r.p_Nu xs25_53,
    mul_nonneg _r.p_Nl xs25_45,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _p.p_az xs25_45,
    mul_nonneg _p.p_ar _sbonus,
    mul_nonneg _r.p_joint xs25_53,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowG,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell23x5
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 11/24 ≤ d) (_du : d ≤ 23/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_45 : 0 ≤ s-(d+((5*(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv64,valw45]
  have valh31 := line31 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh31 := sub_nonneg.mpr valh31
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_53 : 0 ≤ s-(d+((5*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv64,valw53]
  have j0 := _g.slice
  linarith only [mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu xs64_45,
    _r.p_N,
    _r.p_uv,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_m,
    mul_nonneg _r.p_s0 xs64_45,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 xh31,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xh31,
    mul_nonneg _r.p_z xs64_45,
    mul_nonneg _r.p_Nu xh31,
    mul_nonneg _r.p_Nl xs64_45,
    mul_nonneg _r.p_tl xs64_45,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv xs64_53,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_joint xh31,
    mul_nonneg _r.p_joint xs64_53,
    mul_nonneg _sbonus xs64_53,
    _r.failed,
    j0,
    _r.raised,
    _r.lowG]

set_option maxHeartbeats 4000000 in
lemma cell23x6
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 23/48 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 11/24 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_122 : 0 ≤ s-(d+((5*(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv64,valw122]
  have valh156 := line156 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh156 := sub_nonneg.mpr valh156
  linarith only [mul_nonneg xhl _r.p_uv,
    mul_nonneg xhu _r.p_N,
    mul_nonneg xhu _p.p_a,
    mul_nonneg xhu _p.p_az,
    mul_nonneg xdu _r.p_s0,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _p.p_a,
    mul_nonneg xvl _p.p_ar,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwu _r.p_s0,
    mul_nonneg xwu _p.p_ar,
    xs64_122,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_ml _r.p_tu,
    mul_nonneg _r.p_ml xh156,
    mul_nonneg _r.p_N _r.p_tl,
    mul_nonneg _r.p_N _r.p_ul,
    mul_nonneg _r.p_N _r.p_joint,
    mul_nonneg _r.p_Nu xs64_122,
    mul_nonneg _r.p_tu _r.p_ul,
    mul_nonneg _r.p_tu _r.p_uv,
    mul_nonneg _r.p_tu _p.p_a,
    mul_nonneg _r.p_tu _p.p_ar,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_uv _p.p_a,
    mul_nonneg _r.p_uv _p.p_az,
    mul_nonneg _r.p_uv _p.p_ar,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _p.p_a xs64_122,
    mul_nonneg _r.p_joint xs64_122,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _r.lowG]

end Frankl.QuarterFC
