module

public import Frankl.FourthLines

/-!
# Large maximum and first interval, part 2
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell21x7
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have j0 := _g.slice
  unfold firstScale at j0
  linarith only [mul_nonneg xhl _r.p_joint,
    mul_nonneg xvl _r.p_ml,
    _r.p_N,
    _r.p_tu,
    _r.p_uv,
    _p.p_sb,
    xs2_10,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _p.p_sb,
    mul_nonneg _r.p_s0 _r.p_s0,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s0 xh102,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_tl xh102,
    mul_nonneg _r.p_tv xs2_10,
    mul_nonneg _r.p_ul xh102,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _r.p_joint,
    mul_nonneg _r.p_joint xs2_10,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell21x8
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_10 : 0 ≤ s-(d+((1/2)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv3,valw10]
  linarith only [xhu,
    xvu,
    _p.p_sb,
    xs3_10]

set_option maxHeartbeats 4000000 in
lemma cell21x9
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_53 : 0 ≤ s-(d+((1/2)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv3,valw53]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy15 := line15 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvu _r.p_d2,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu _r.p_joint,
    mul_nonneg xwl xwu,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_ul,
    _r.p_N,
    _r.p_Nl,
    _r.p_tu,
    _p.p_sb,
    xs3_53,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_sb,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s0 xs3_53,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nu xs3_53,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _r.p_joint,
    mul_nonneg _r.p_joint xs3_53,
    _r.failed,
    _p.regular,
    _g.twice,
    _r.lowF,
    _r.raised,
    valy15,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell21x10
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_53 : 0 ≤ s-(d+((3*(h-d)-1/4)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv11,valw53]
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  linarith only [mul_nonneg xhu _r.p_tv,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwl xwu,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu _p.p_sb,
    _r.p_N,
    _r.p_tu,
    xs11_53,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d2 xs11_53,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_ml xh21,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_tv xs11_53,
    mul_nonneg _r.p_ul xh21,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _r.p_uv xs11_53,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _r.p_joint,
    mul_nonneg _r.p_joint xs11_53,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell21x11
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 5/8 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_122 : 0 ≤ s-(d+((3*(h-d)-1/4)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv11,valw122]
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have valh265 := line265 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh265 := sub_nonneg.mpr valh265
  linarith only [mul_nonneg xdu xs11_122,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_ul,
    mul_nonneg xvu _r.p_um,
    mul_nonneg xwl xh265,
    _r.p_N,
    _r.p_Nl,
    _r.p_tu,
    mul_nonneg _r.p_hmin xh265,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d2 xs11_122,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_m xh265,
    mul_nonneg _r.p_N xh265,
    mul_nonneg _r.p_tv xs11_122,
    mul_nonneg _r.p_ul xh265,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _r.p_uv xs11_122,
    mul_nonneg _r.p_um xs11_122,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _r.p_joint,
    mul_nonneg _r.p_joint xs11_122,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell21x12
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : First h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (firstScale d (1/2-d) s))
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 7/24 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_122 : 0 ≤ s-(d+((2*(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv6,valw122]
  have valv19 := line19 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs19_122 : 0 ≤ s-(d+((5/8)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv19,valw122]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  linarith only [mul_nonneg xvl _r.p_ml,
    mul_nonneg xwl _r.p_joint,
    mul_nonneg xwu xs6_122,
    mul_nonneg xwu xs19_122,
    _r.p_N,
    _r.p_tu,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d1 _p.p_sb,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s0 xh1,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_joint,
    mul_nonneg _r.p_s1 xs19_122,
    mul_nonneg _r.p_ml xh1,
    mul_nonneg _r.p_ml xs19_122,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_tv xs6_122,
    mul_nonneg _r.p_ul xh1,
    mul_nonneg _r.p_uv _p.p_sb,
    mul_nonneg _r.p_uv xs6_122,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _r.p_joint,
    mul_nonneg _r.p_joint xs6_122,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

end Frankl.QuarterFC
