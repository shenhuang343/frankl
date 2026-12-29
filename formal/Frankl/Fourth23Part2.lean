module

public import Frankl.FourthLines

/-!
# Large maximum and third interval, part 2
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell23x7
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdu := sub_nonneg.mpr _du
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_10 : 0 ≤ s-(d+(((h-d)+1/4)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv7,valw10]
  have j0 := _g.slice
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy3 := line3 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _r.p_tv,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xdu xh102,
    mul_nonneg xvl xh102,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwu xs7_10,
    _r.p_N,
    _r.p_um,
    _p.p_ar,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d2 _p.p_ar,
    mul_nonneg _r.p_s0 _r.p_um,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv _p.p_sa,
    mul_nonneg _r.p_tv _sbonus,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _r.p_um xs7_10,
    mul_nonneg _p.p_sa _r.p_joint,
    mul_nonneg _p.p_az xh102,
    mul_nonneg _p.p_ar xh102,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0,
    valy3,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell23x8
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvu := sub_nonneg.mpr _vu
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_53 : 0 ≤ s-(d+((3*(h-d))+(4-4*(h+d)))/2) := by
    linarith only [hs,valv2,valw53]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have j0 := _g.slice
  linarith only [mul_nonneg xhl xvu,
    mul_nonneg xhl _r.p_tv,
    mul_nonneg xhl _r.p_um,
    mul_nonneg xhu _r.p_N,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl _r.p_um,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu _p.p_sa,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _p.p_a,
    mul_nonneg _r.p_hmin _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_ml xs2_53,
    mul_nonneg _r.p_R _r.p_N,
    mul_nonneg _r.p_N _p.p_a,
    mul_nonneg _r.p_N _p.p_az,
    mul_nonneg _r.p_Nu xs2_53,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_uv _p.p_a,
    mul_nonneg _r.p_uv _p.p_az,
    mul_nonneg _r.p_uv _p.p_ar,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _p.p_a xs2_53,
    mul_nonneg _p.p_az xh102,
    mul_nonneg _p.p_ar xh102,
    mul_nonneg _r.p_joint xs2_53,
    mul_nonneg _sbonus xs2_53,
    mul_nonneg xh102 xh102,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell23x9
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Last h d (1/2-d) s m t a H)
    (_g : Large h d s m l t u W H J ((s-d)/7))
    (_sbonus : 0 ≤ 3/4-s)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvl := sub_nonneg.mpr _vl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_10 : 0 ≤ s-(d+((1/2)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv3,valw10]
  have j0 := _g.slice
  linarith only [mul_nonneg xvl xh1,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu xs3_10,
    _r.p_N,
    _r.p_tu,
    _r.p_um,
    _p.p_sa,
    xs3_10,
    mul_nonneg _r.p_d0 _p.p_ar,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs3_10,
    mul_nonneg _r.p_ml xs3_10,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_Nl _p.p_sa,
    mul_nonneg _r.p_tu _sbonus,
    mul_nonneg _r.p_tv _sbonus,
    mul_nonneg _r.p_tv xs3_10,
    mul_nonneg _r.p_uv _p.p_sa,
    mul_nonneg _r.p_uv _sbonus,
    mul_nonneg _p.p_sa _r.p_joint,
    mul_nonneg _r.p_joint xs3_10,
    mul_nonneg xh1 xs3_10,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice,
    j0]

end Frankl.QuarterFC
