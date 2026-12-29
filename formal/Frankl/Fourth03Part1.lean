module

public import Frankl.FourthLines

/-!
# Low maximum and third interval, part 1
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell03x1
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/4 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv1 := line1 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs1_3 : 0 ≤ s-(d+(((h-d))+(1/2))/2) := by
    linarith only [hs,valv1,valw3]
  linarith only [mul_nonneg xdu _r.p_s0,
    mul_nonneg xvl _r.p_s0,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvu _r.p_m,
    mul_nonneg xvu _r.p_N,
    xwu,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu xs1_3,
    _r.p_m,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xs1_3,
    mul_nonneg _r.p_N xs1_3,
    mul_nonneg _p.p_sa _p.p_sa,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised]

set_option maxHeartbeats 4000000 in
lemma cell03x2
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_1 : 0 ≤ s-(d+((2*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv6,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy3 := line3 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xhu,
    mul_nonneg xhu _r.p_s0,
    mul_nonneg xhu _r.p_Nl,
    mul_nonneg xhu xh9,
    mul_nonneg xvl _p.p_sa,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xs6_1,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_N xs6_1,
    mul_nonneg _r.p_Nu _p.p_sa,
    mul_nonneg _p.p_sa _p.p_sa,
    _r.high,
    valy3,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell03x3
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_1 : 0 ≤ s-(d+((1/2)+((h+d)))/2) := by
    linarith only [hs,valv3,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu _p.p_sa,
    mul_nonneg xvu xwl,
    xvu,
    mul_nonneg xvu _r.p_d0,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xwu xwu,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xs3_1,
    mul_nonneg _r.p_m _s2,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised,
    valy9,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell03x4
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 9/16 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_40 : 0 ≤ s-(d+(((h-d)+1/4)+(5/8))/2) := by
    linarith only [hs,valv7,valw40]
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvl _p.p_sa,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu xs7_40,
    xwu,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _r.p_Nl,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xs7_40,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg xs7_40 xs7_40,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell03x5
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_21 : 0 ≤ s-(d+(((h-d)+1/4)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv7,valw21]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvu xvu,
    xvu,
    mul_nonneg xvu _r.p_s1,
    mul_nonneg xvu _r.p_Nl,
    _r.p_m,
    _r.p_N,
    _p.p_sa,
    _p.p_ar,
    mul_nonneg _r.p_d2 _r.p_l,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_N _s2,
    mul_nonneg _r.p_Nl _p.p_sa,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg xs7_21 xs7_21,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell03x6
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_1 : 0 ≤ s-(d+((1/2)+((h+d)))/2) := by
    linarith only [hs,valv3,valw1]
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  linarith only [mul_nonneg xhu _r.p_m,
    xdu,
    mul_nonneg xdu _r.p_s0,
    mul_nonneg xdu _s2,
    mul_nonneg xvu _r.p_m,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _p.p_ar,
    _r.p_N,
    _p.p_az,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_az,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_m xs3_1,
    mul_nonneg _p.p_az xh4,
    mul_nonneg _p.p_ar xs3_1,
    _r.high,
    _r.lowF,
    _r.failed,
    _p.regular,
    _r.raised]

end Frankl.QuarterFC
