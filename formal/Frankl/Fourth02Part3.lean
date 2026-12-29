module

public import Frankl.FourthLines

/-!
# Low maximum and second interval, part 3
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell02x13
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  have xwu := sub_nonneg.mpr _wu
  linarith only [mul_nonneg xhu _r.p_l,
    mul_nonneg xhu _r.p_N,
    mul_nonneg xdl _p.p_ar,
    mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_z,
    mul_nonneg xdu _p.p_b,
    mul_nonneg xdu _p.p_br,
    mul_nonneg xdu _p.p_ab,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _p.p_ar,
    mul_nonneg xvu _p.p_b,
    mul_nonneg xvu _p.p_bz,
    mul_nonneg xvu _p.p_br,
    mul_nonneg xvu xs3_15,
    mul_nonneg xwu xs3_15,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs3_15,
    mul_nonneg _r.p_m _p.p_ar,
    mul_nonneg _r.p_N _r.p_tl,
    mul_nonneg _r.p_N _r.p_tv,
    mul_nonneg _r.p_N _p.p_b,
    mul_nonneg _r.p_N _p.p_bz,
    mul_nonneg _p.p_az _p.p_az,
    mul_nonneg _p.p_az _p.p_b,
    mul_nonneg _p.p_az _p.p_ab,
    mul_nonneg _p.p_ar _p.p_ar,
    mul_nonneg _p.p_ar xs3_15,
    mul_nonneg _p.p_b xs3_15,
    mul_nonneg _p.p_ab xs3_15,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell02x14
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_1 : 0 ≤ s-(d+((1/2)+((h+d)))/2) := by
    linarith only [hs,valv3,valw1]
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xvl xvu,
    xvl,
    mul_nonneg xvl _r.p_s1,
    _p.p_sb,
    mul_nonneg _r.p_d2 xs3_1,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xh4,
    mul_nonneg _p.p_sb _p.p_sb,
    _r.high,
    valy6,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x15
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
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
  linarith only [mul_nonneg xdu _r.p_s1,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _r.p_Nu,
    xwu,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xs9_1,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 xs9_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs9_1,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs9_1,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh4,
    mul_nonneg _p.p_sb xs9_1,
    _r.failed,
    _p.regular,
    _r.raised,
    valy9,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x16
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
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
  linarith only [xdu,
    mul_nonneg xvl xwu,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xs9_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _p.p_sb,
    mul_nonneg _r.p_s0 xs9_40,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs9_40,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs9_40,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg xh52 xs9_40,
    _r.failed,
    _p.regular,
    _r.raised,
    valy9,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x17
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 23/48)
    (_dl : 3/16 ≤ d) (_du : d ≤ 5/24)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_1 : 0 ≤ s-(d+((3*(h-d)-1/4)+((h+d)))/2) := by
    linarith only [hs,valv11,valw1]
  have valh60 := line60 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh60 := sub_nonneg.mpr valh60
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xdu _r.p_s1,
    xvl,
    mul_nonneg xwu _r.p_s1,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xs11_1,
    mul_nonneg _r.p_s0 xs11_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_ml xs11_1,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs11_1,
    mul_nonneg _r.p_Nl xs11_1,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xs11_1,
    mul_nonneg xh60 xs11_1,
    _r.failed,
    _p.regular,
    _r.raised,
    valy9,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x18
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvl := sub_nonneg.mpr _vl
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_15 : 0 ≤ s-(d+((2*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv6,valw15]
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  linarith only [mul_nonneg xhu xvl,
    mul_nonneg xhu _r.p_l,
    mul_nonneg xhu _r.p_N,
    mul_nonneg xhu _p.p_sa,
    mul_nonneg xdl _p.p_ar,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _p.p_b,
    mul_nonneg xdu _p.p_br,
    mul_nonneg xdu xs6_15,
    mul_nonneg xvl _p.p_a,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xvu xs6_15,
    mul_nonneg xwu _p.p_ab,
    mul_nonneg xwu xs6_15,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs6_15,
    mul_nonneg _r.p_m _p.p_ar,
    mul_nonneg _r.p_N _p.p_ar,
    mul_nonneg _r.p_N _p.p_b,
    mul_nonneg _r.p_N _p.p_bz,
    mul_nonneg _r.p_N _p.p_ab,
    mul_nonneg _p.p_az _p.p_az,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_az _p.p_b,
    mul_nonneg _p.p_az _p.p_br,
    mul_nonneg _p.p_az _p.p_ab,
    mul_nonneg _p.p_ar _p.p_ar,
    mul_nonneg _p.p_b xs6_15,
    mul_nonneg _p.p_br xs6_15,
    mul_nonneg _p.p_ab xs6_15,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

end Frankl.QuarterFC
