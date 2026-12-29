module

public import Frankl.FourthLines

/-!
# Low maximum and second interval, part 2
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell02x7
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 9/16) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_102 : 0 ≤ s-(d+(((h-d)+1/4)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv7,valw102]
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu _r.p_Nl,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwl xs7_102,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 xs7_102,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs7_102,
    mul_nonneg _r.p_Nl xs7_102,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh19,
    mul_nonneg _p.p_sb xs7_102,
    mul_nonneg xh19 xh19,
    _r.high,
    valy9,
    hz,
    _r.failed,
    _p.regular,
    _r.raised]

set_option maxHeartbeats 4000000 in
lemma cell02x8
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xvl := sub_nonneg.mpr _vl
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_1 : 0 ≤ s-(d+((2*(h-d)+1/8)+((h+d)))/2) := by
    linarith only [hs,valv26,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_R,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvl xh19,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xs26_1,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs26_1,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N _p.p_sb,
    mul_nonneg _r.p_N xs26_1,
    mul_nonneg _r.p_Nl xs26_1,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs26_1,
    mul_nonneg xh19 xh19,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x9
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_1 : 0 ≤ s-(d+((1/2)+((h+d)))/2) := by
    linarith only [hs,valv3,valw1]
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xvl xwu,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xwu _r.p_d2,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xs3_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 xs3_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh19,
    _r.failed,
    _p.regular,
    _r.raised,
    valy9,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x10
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 9/16 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_40 : 0 ≤ s-(d+(((h-d)+1/4)+(5/8))/2) := by
    linarith only [hs,valv7,valw40]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu xhu,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sb,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xs7_40,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_Nl xs7_40,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x11
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_40 : 0 ≤ s-(d+(((h-d)+1/4)+(5/8))/2) := by
    linarith only [hs,valv7,valw40]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu xhu,
    mul_nonneg xhu _r.p_Nl,
    mul_nonneg xhu _p.p_sb,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwl xwl,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xs7_40,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_Nl xs7_40,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x12
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 3/16 ≤ d) (_du : d ≤ 11/48)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_1 : 0 ≤ s-(d+((3/4-(h-d))+((h+d)))/2) := by
    linarith only [hs,valv117,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xvu,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xwu xwu,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xs117_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs117_1,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_R xs117_1,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy19,
    hz]

end Frankl.QuarterFC
