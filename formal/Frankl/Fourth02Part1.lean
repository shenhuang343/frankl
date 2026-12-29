module

public import Frankl.FourthLines

/-!
# Low maximum and second interval, part 1
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell02x1
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/4 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    xvl,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl xh9,
    _p.p_sb,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs7_3,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh9,
    _r.high,
    valy6,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x2
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 3/8 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw4 := line4 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_4 : 0 ≤ s-(d+((2*(h-d)+1/8)+(1-(h+d)))/2) := by
    linarith only [hs,valv22,valw4]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvu xwl,
    xvu,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xwu _p.p_sa,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m xh6,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xs22_4,
    mul_nonneg xh6 xs22_4,
    mul_nonneg xs22_4 xs22_4,
    _r.high,
    valy9,
    hz,
    _r.failed,
    _p.regular,
    _r.raised]

set_option maxHeartbeats 4000000 in
lemma cell02x3
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/16 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw52 := line52 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_52 : 0 ≤ s-(d+((3*(h-d))+(3/2-2*(h+d)))/2) := by
    linarith only [hs,valv2,valw52]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvl _p.p_sa,
    mul_nonneg xvu xh6,
    xwu,
    mul_nonneg xwu _r.p_s1,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xs2_52,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m xh6,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _p.p_sa _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xh6 xs2_52,
    mul_nonneg xs2_52 xs2_52,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x4
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 3/8 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw4 := line4 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_4 : 0 ≤ s-(d+(((h-d)+1/4)+(1-(h+d)))/2) := by
    linarith only [hs,valv7,valw4]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvl xvl,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xwl xwu,
    xwu,
    mul_nonneg xwu _p.p_sb,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m xh9,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh9,
    mul_nonneg xs7_4 xs7_4,
    _r.high,
    valy9,
    hz,
    _r.failed,
    _p.regular,
    _r.raised]

set_option maxHeartbeats 4000000 in
lemma cell02x5
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/4 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _s2,
    xwu,
    _p.p_sb,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs3_3,
    mul_nonneg _p.p_sb _p.p_sb,
    _r.high,
    valy6,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x6
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_1 : 0 ≤ s-(d+((3*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv2,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xwl xwl,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    _p.p_sa,
    xs2_1,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs2_1,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_R _p.p_sa,
    mul_nonneg _r.p_N xs2_1,
    mul_nonneg _r.p_Nl xs2_1,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa _s2,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs2_1,
    mul_nonneg xs2_1 xs2_1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

end Frankl.QuarterFC
