module

public import Frankl.FourthLines

/-!
# Low maximum and second interval, part 4
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell02x19
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_1 : 0 ≤ s-(d+((1-(h-d))+((h+d)))/2) := by
    linarith only [hs,valv4,valw1]
  linarith only [xdu,
    _p.p_sb,
    xs4_1]

set_option maxHeartbeats 4000000 in
lemma cell02x20
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_15 : 0 ≤ s-(d+((1-(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv4,valw15]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xvl xh102,
    xwu,
    _p.p_sb,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs4_15,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh102,
    mul_nonneg xh102 xs4_15,
    _r.high,
    valy6,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x21
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv9,valw3]
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv9,valw15]
  linarith only [mul_nonneg xhl xhu,
    mul_nonneg xhl _p.p_ar,
    mul_nonneg xhl _p.p_b,
    mul_nonneg xhu _r.p_N,
    mul_nonneg xhu _p.p_az,
    mul_nonneg xhu xs9_3,
    mul_nonneg xdl _p.p_ar,
    mul_nonneg xdu xdu,
    mul_nonneg xdu _p.p_ab,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xvu _p.p_az,
    mul_nonneg _r.p_hmax xs9_15,
    mul_nonneg _r.p_s1 _p.p_az,
    mul_nonneg _r.p_ml xs9_3,
    mul_nonneg _r.p_ml xs9_15,
    mul_nonneg _r.p_N _p.p_b,
    mul_nonneg _r.p_N _p.p_bz,
    mul_nonneg _r.p_N _p.p_br,
    mul_nonneg _p.p_a xs9_3,
    mul_nonneg _p.p_az _p.p_az,
    mul_nonneg _p.p_az _p.p_b,
    mul_nonneg _p.p_az _p.p_br,
    mul_nonneg _p.p_az _p.p_ab,
    mul_nonneg _p.p_b xs9_15,
    mul_nonneg _p.p_br xs9_3,
    mul_nonneg _p.p_br xs9_15,
    mul_nonneg _p.p_ab xs9_3,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell02x22
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/6)
    (_vl : 5/12 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xvl xh1,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xwl _r.p_s1,
    _r.p_s1,
    _p.p_sb,
    mul_nonneg _r.p_hmin _r.p_s1,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh1,
    _r.high,
    valy6,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x23
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_3 : 0 ≤ s-(d+((1-(h-d))+(1/2))/2) := by
    linarith only [hs,valv4,valw3]
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xvl _r.p_s1,
    _r.p_N,
    _p.p_az,
    xs4_3,
    mul_nonneg _r.p_s0 _p.p_az,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xh21,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa _p.p_ab,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh1,
    mul_nonneg xh1 xh1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x24
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 7/8) : False := by
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_10 : 0 ≤ s-(d+(((h-d)+1/4)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv9,valw10]
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs4_10 : 0 ≤ s-(d+((1-(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv4,valw10]
  linarith only [xhu,
    mul_nonneg xhu _r.p_s0,
    mul_nonneg xhu _r.p_Nl,
    _r.p_N,
    _p.p_sa,
    _p.p_az,
    xs9_10,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s0 xs9_10,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _p.p_ar,
    mul_nonneg _r.p_s1 xs4_10,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa _p.p_ab,
    mul_nonneg _p.p_sa _s2,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar xs9_10,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

end Frankl.QuarterFC
