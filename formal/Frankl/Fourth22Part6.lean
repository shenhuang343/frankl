module

public import Frankl.FourthLines

/-!
# Large maximum and second interval, part 6
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell22x31
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdu := sub_nonneg.mpr _du
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_10 : 0 ≤ s-(d+(((h-d)+1/4)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv7,valw10]
  have xwl := sub_nonneg.mpr _wl
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs22_10 : 0 ≤ s-(d+((2*(h-d)+1/8)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv22,valw10]
  have j0 := _g.slice
  unfold nextScale at j0
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy3 := line3 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _r.p_tv,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu xh102,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu xs7_10,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl _r.p_um,
    _r.p_N,
    _p.p_br,
    xs2_10,
    mul_nonneg _r.p_d1 _r.p_N,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_ml xh102,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh102,
    mul_nonneg _p.p_sb xs2_10,
    mul_nonneg _p.p_bz xh102,
    mul_nonneg _p.p_br xs22_10,
    mul_nonneg _r.p_joint xs2_10,
    mul_nonneg xh102 xs7_10,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice,
    j0,
    valy3,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell22x32
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_53 : 0 ≤ s-(d+((3*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv2,valw53]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhl _r.p_tv,
    mul_nonneg xhl _r.p_um,
    mul_nonneg xhl _r.p_joint,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl _r.p_um,
    mul_nonneg xvl xh102,
    _r.p_N,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _p.p_sb,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 xh102,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs2_53,
    mul_nonneg _r.p_ml xh102,
    mul_nonneg _r.p_m xh102,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_tl xh102,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_ul _p.p_sb,
    mul_nonneg _r.p_um xs2_53,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs2_53,
    mul_nonneg _r.p_joint xs2_53,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x33
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_10 : 0 ≤ s-(d+((1/2)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv3,valw10]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  linarith only [mul_nonneg xhu _r.p_Nl,
    mul_nonneg xhu _r.p_tl,
    mul_nonneg xhu _r.p_ul,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvu _r.p_uv,
    _r.p_N,
    _r.p_tu,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs3_10,
    mul_nonneg _r.p_ml xh102,
    mul_nonneg _r.p_ml xs3_10,
    mul_nonneg _r.p_R xs3_10,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_tv xs3_10,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs3_10,
    mul_nonneg xh102 xh102,
    mul_nonneg xh102 xs3_10,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell22x34
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 7/12 ≤ h) (_hu : h ≤ 29/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_53 : 0 ≤ s-(d+((3/4-(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv117,valw53]
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_45 : 0 ≤ s-(d+((3/4-(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv117,valw45]
  have valh127 := line127 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh127 := sub_nonneg.mpr valh127
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_joint,
    xvu,
    mul_nonneg xvu _r.p_d2,
    mul_nonneg xvu _r.p_ml,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_joint,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu xs117_53,
    _r.p_N,
    _r.p_tu,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs117_45,
    mul_nonneg _r.p_ml xs117_45,
    mul_nonneg _r.p_N xh127,
    mul_nonneg _r.p_tl xs117_45,
    mul_nonneg _r.p_tv xs117_53,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_joint xs117_53,
    mul_nonneg xh127 xs117_45,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell22x35
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_122 : 0 ≤ s-(d+((3/4-(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv117,valw122]
  have xwu := sub_nonneg.mpr _wu
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  linarith only [mul_nonneg xdu _p.p_az,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_hmin,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xvu _r.p_joint,
    mul_nonneg xvu xs117_122,
    mul_nonneg xwl xwu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl _p.p_ar,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu _p.p_az,
    mul_nonneg xwu xs117_122,
    _r.p_N,
    _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_ml xh21,
    mul_nonneg _r.p_ml xs117_122,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv xs117_122,
    mul_nonneg _r.p_ul _p.p_sa,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa _p.p_ab,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell22x36
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 3/8 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_122 : 0 ≤ s-(d+((1/2)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv3,valw122]
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  linarith only [mul_nonneg xhl _p.p_sa,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl _r.p_um,
    mul_nonneg xdl _r.p_joint,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _p.p_br,
    mul_nonneg xvu xs3_122,
    mul_nonneg xwl xwu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_bz,
    mul_nonneg xwu xs3_122,
    _r.p_N,
    _r.p_Nl,
    _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xh21,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_ul xh21,
    mul_nonneg _r.p_ul xs3_122,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _r.p_um _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xs3_122,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

end Frankl.QuarterFC
