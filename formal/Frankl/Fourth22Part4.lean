module

public import Frankl.FourthLines

/-!
# Large maximum and second interval, part 4
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell22x19
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 73/192 ≤ h) (_hu : h ≤ 37/96)
    (_dl : 35/96 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/96 ≤ h-d) (_vu : h-d ≤ 1/48)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 73/96) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valh289 := line289 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh289 := sub_nonneg.mpr valh289
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw160 := line160 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_160 : 0 ≤ s-(d+((6*(h-d))+(2*(h+d)-1))/2) := by
    linarith only [hs,valv145,valw160]
  have valh186 := line186 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh186 := sub_nonneg.mpr valh186
  have valv128 := line128 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs128_160 : 0 ≤ s-(d+((4*(h-d)+1/32)+(2*(h+d)-1))/2) := by
    linarith only [hs,valv128,valw160]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xh289,
    xwl,
    mul_nonneg xwl _r.p_s0,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_joint,
    mul_nonneg xwu xs145_160,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh186,
    mul_nonneg _r.p_N xh186,
    mul_nonneg _r.p_tl xs128_160,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs128_160,
    mul_nonneg xs145_160 xs145_160,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x20
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 37/96 ≤ h) (_hu : h ≤ 19/48)
    (_dl : 35/96 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/96 ≤ h-d) (_vu : h-d ≤ 1/48)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 37/48) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have valh120 := line120 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh120 := sub_nonneg.mpr valh120
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv128 := line128 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw160 := line160 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs128_160 : 0 ≤ s-(d+((4*(h-d)+1/32)+(2*(h+d)-1))/2) := by
    linarith only [hs,valv128,valw160]
  have xwl := sub_nonneg.mpr _wl
  have valv269 := line269 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs269_160 : 0 ≤ s-(d+((5*(h-d)+1/64)+(2*(h+d)-1))/2) := by
    linarith only [hs,valv269,valw160]
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs145_160 : 0 ≤ s-(d+((6*(h-d))+(2*(h+d)-1))/2) := by
    linarith only [hs,valv145,valw160]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [xhl,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh120,
    mul_nonneg xvu xs128_160,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl xh120,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs128_160,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs128_160,
    mul_nonneg _r.p_tl xs128_160,
    mul_nonneg _r.p_tl xs269_160,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs145_160,
    mul_nonneg xs145_160 xs145_160,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x21
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 37/96 ≤ h) (_hu : h ≤ 19/48)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 37/48) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw160 := line160 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs56_160 : 0 ≤ s-(d+((3*(h-d)+1/16)+(2*(h+d)-1))/2) := by
    linarith only [hs,valv56,valw160]
  have xwl := sub_nonneg.mpr _wl
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs64_160 : 0 ≤ s-(d+((5*(h-d))+(2*(h+d)-1))/2) := by
    linarith only [hs,valv64,valw160]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xs56_160,
    xwl,
    mul_nonneg xwl _r.p_s0,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_joint,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs56_160,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs56_160,
    mul_nonneg _r.p_N xs64_160,
    mul_nonneg _r.p_tl xs56_160,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs56_160,
    mul_nonneg xs56_160 xs64_160,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x22
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 19/48 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 19/24) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have valh69 := line69 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh69 := sub_nonneg.mpr valh69
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw213 := line213 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs56_213 : 0 ≤ s-(d+((3*(h-d)+1/16)+((h+d)-1/4))/2) := by
    linarith only [hs,valv56,valw213]
  have xwl := sub_nonneg.mpr _wl
  have valv128 := line128 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs128_213 : 0 ≤ s-(d+((4*(h-d)+1/32)+((h+d)-1/4))/2) := by
    linarith only [hs,valv128,valw213]
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs64_213 : 0 ≤ s-(d+((5*(h-d))+((h+d)-1/4))/2) := by
    linarith only [hs,valv64,valw213]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [xhl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh69,
    mul_nonneg xvu xs56_213,
    mul_nonneg xwl xh69,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs56_213,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs56_213,
    mul_nonneg _r.p_tl xs56_213,
    mul_nonneg _r.p_tl xs128_213,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs64_213,
    mul_nonneg xs64_213 xs64_213,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x23
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 19/48 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 19/24) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw213 := line213 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_213 : 0 ≤ s-(d+((2*(h-d)+1/8)+((h+d)-1/4))/2) := by
    linarith only [hs,valv22,valw213]
  have xwl := sub_nonneg.mpr _wl
  have valh69 := line69 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh69 := sub_nonneg.mpr valh69
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs25_213 : 0 ≤ s-(d+((4*(h-d))+((h+d)-1/4))/2) := by
    linarith only [hs,valv25,valw213]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl xvu,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xs22_213,
    xwl,
    mul_nonneg xwl _r.p_Nu,
    mul_nonneg xwl _r.p_joint,
    mul_nonneg xwl xh69,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_213,
    mul_nonneg _r.p_ml xs22_213,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs25_213,
    mul_nonneg _r.p_N xs25_213,
    mul_nonneg _r.p_tl xs22_213,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs25_213,
    mul_nonneg xs22_213 xs25_213,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x24
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 19/48)
    (_dl : 3/8 ≤ d) (_du : d ≤ 19/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/48)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 19/24) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have valh254 := line254 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh254 := sub_nonneg.mpr valh254
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw213 := line213 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_213 : 0 ≤ s-(d+((6*(h-d))+((h+d)-1/4))/2) := by
    linarith only [hs,valv145,valw213]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhu _r.p_N,
    mul_nonneg xhu _r.p_uv,
    mul_nonneg xdl xvl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_joint,
    mul_nonneg xdl xh254,
    mul_nonneg xvl xvl,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xs145_213,
    _r.p_N,
    mul_nonneg _r.p_ml _p.p_ab,
    mul_nonneg _r.p_ml xs145_213,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_l _p.p_bz,
    mul_nonneg _r.p_l _p.p_ab,
    mul_nonneg _r.p_m _r.p_m,
    mul_nonneg _r.p_m _r.p_uv,
    mul_nonneg _r.p_m _r.p_um,
    mul_nonneg _r.p_m _p.p_az,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_m _p.p_b,
    mul_nonneg _r.p_m _p.p_br,
    mul_nonneg _r.p_tl xh254,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_uv _p.p_b,
    mul_nonneg _r.p_uv _p.p_br,
    mul_nonneg _r.p_um _p.p_br,
    _r.failed,
    j0,
    _r.raised,
    _r.lowF]

end Frankl.QuarterFC
