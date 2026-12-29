module

public import Frankl.FourthLines

/-!
# Low maximum and third interval, part 2
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell03x7
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_1 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)))/2) := by
    linarith only [hs,valv9,valw1]
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xvu,
    mul_nonneg xvl xwu,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _p.p_az,
    mul_nonneg xwu _r.p_d2,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _p.p_sa,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_az,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xs9_1,
    mul_nonneg _p.p_ar _s2,
    mul_nonneg _p.p_ar xh4,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    valy9,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell03x8
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_40 : 0 ≤ s-(d+(((h-d)+1/4)+(5/8))/2) := by
    linarith only [hs,valv9,valw40]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xdl,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _p.p_az,
    mul_nonneg xwl xwl,
    mul_nonneg xwu xs9_40,
    _r.p_m,
    _r.p_N,
    _p.p_az,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_az,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xs9_40,
    mul_nonneg _p.p_ar _s2,
    mul_nonneg _p.p_ar xh52,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    valy9,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell03x9
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_21 : 0 ≤ s-(d+((2*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv6,valw21]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu _r.p_Nl,
    mul_nonneg xvu xs6_21,
    _r.p_m,
    _r.p_N,
    _p.p_sa,
    _p.p_az,
    _p.p_ar,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_s1 _p.p_az,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xs6_21,
    mul_nonneg _r.p_N _s2,
    mul_nonneg _r.p_N xs6_21,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg _p.p_ar xh52,
    mul_nonneg xs6_21 xs6_21,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell03x10
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwu := sub_nonneg.mpr _wu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_1 : 0 ≤ s-(d+((1-(h-d))+((h+d)))/2) := by
    linarith only [hs,valv4,valw1]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl xwu,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xdu xvl,
    mul_nonneg xdu xs4_1,
    mul_nonneg xvl xwu,
    mul_nonneg xwu xs4_1,
    _r.p_N,
    _p.p_az,
    mul_nonneg _r.p_hmin _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_az,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _p.p_az xh102,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    valy6,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell03x11
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xhl xh102,
    _r.p_N,
    _p.p_az,
    _p.p_ar,
    xs3_15,
    mul_nonneg _r.p_d2 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_az,
    mul_nonneg _r.p_s1 xs3_15,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs3_15,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg _p.p_az xh102,
    mul_nonneg _p.p_ar xs3_15,
    mul_nonneg xh102 xs3_15,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised]

set_option maxHeartbeats 4000000 in
lemma cell03x12
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/6)
    (_vl : 5/12 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv52 := line52 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs52_15 : 0 ≤ s-(d+((3/2-2*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv52,valw15]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl xvu,
    mul_nonneg xdu _p.p_sa,
    mul_nonneg xwl _r.p_s1,
    _r.p_N,
    _p.p_az,
    _p.p_ar,
    mul_nonneg _r.p_hmin _r.p_s1,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs52_15,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg _p.p_az xh1,
    mul_nonneg _p.p_ar xh21,
    _r.high,
    valy6,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

end Frankl.QuarterFC
