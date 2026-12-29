module

public import Frankl.FourthLines

/-!
# Low maximum and first interval, part 1
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell01x1
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/4 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  linarith only [xdu,
    xvl,
    _p.p_sb,
    xs7_3]

set_option maxHeartbeats 4000000 in
lemma cell01x2
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 3/8 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw4 := line4 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_4 : 0 ≤ s-(d+((2*(h-d)+1/8)+(1-(h+d)))/2) := by
    linarith only [hs,valv22,valw4]
  linarith only [xdu,
    xvl,
    _p.p_sb,
    xs22_4]

set_option maxHeartbeats 4000000 in
lemma cell01x3
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/16 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwu := sub_nonneg.mpr _wu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw52 := line52 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_52 : 0 ≤ s-(d+((3*(h-d))+(3/2-2*(h+d)))/2) := by
    linarith only [hs,valv2,valw52]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl xwu,
    mul_nonneg xdl _p.p_ar,
    mul_nonneg xdl _p.p_b,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xvl xwu,
    mul_nonneg xvu _p.p_ab,
    mul_nonneg xvu xs2_52,
    xwu,
    mul_nonneg xwu _r.p_R,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu _p.p_ab,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_m _r.p_R,
    mul_nonneg _r.p_m _r.p_Nu,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_m _p.p_ab,
    mul_nonneg _r.p_R _p.p_ar,
    mul_nonneg _r.p_R _p.p_br,
    mul_nonneg _r.p_N _p.p_a,
    mul_nonneg _r.p_N _p.p_az,
    mul_nonneg _r.p_tl _p.p_br,
    mul_nonneg _r.p_tv _p.p_br,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_a _p.p_ar,
    mul_nonneg _p.p_b _p.p_b,
    mul_nonneg _p.p_b _p.p_ab,
    mul_nonneg _p.p_ab _p.p_ab,
    mul_nonneg _p.p_ab xs2_52,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell01x4
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 3/8 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw4 := line4 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_4 : 0 ≤ s-(d+(((h-d)+1/4)+(1-(h+d)))/2) := by
    linarith only [hs,valv7,valw4]
  linarith only [xvl,
    xwu,
    _p.p_sb,
    xs7_4]

set_option maxHeartbeats 4000000 in
lemma cell01x5
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/4 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  linarith only [xdu,
    _p.p_sb,
    xs3_3]

set_option maxHeartbeats 4000000 in
lemma cell01x6
    (_r : Data h d d s m l N t u W H J)
    (_p : First h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw71 := line71 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_71 : 0 ≤ s-(d+((4*(h-d))+(3*(h+d)-1))/2) := by
    linarith only [hs,valv25,valw71]
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy52 := line52 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _p.p_ab,
    mul_nonneg xhu _r.p_l,
    mul_nonneg xhu _p.p_b,
    mul_nonneg xdl _r.p_ml,
    mul_nonneg xdu _r.p_s0,
    mul_nonneg xdu _p.p_sa,
    mul_nonneg xvl _p.p_b,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_m,
    mul_nonneg xvu _p.p_ar,
    mul_nonneg xvu _p.p_br,
    mul_nonneg xwl _p.p_b,
    mul_nonneg xwu _p.p_ar,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_hmax _r.p_N,
    mul_nonneg _r.p_d0 xs25_71,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _r.p_R,
    mul_nonneg _r.p_tl _p.p_br,
    mul_nonneg _r.p_tu _p.p_br,
    mul_nonneg _p.p_ar _p.p_ar,
    mul_nonneg _p.p_ar _p.p_b,
    mul_nonneg _p.p_ar _p.p_ab,
    mul_nonneg _p.p_b _p.p_b,
    mul_nonneg _p.p_b _p.p_ab,
    mul_nonneg _p.p_bz xs25_71,
    mul_nonneg _p.p_br xh11,
    mul_nonneg _p.p_ab _p.p_ab,
    mul_nonneg _p.p_ab xs25_71,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy52,
    hz]

end Frankl.QuarterFC
