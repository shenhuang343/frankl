module

public import Frankl.FourthLines

/-!
# Large maximum and second interval, part 3
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell22x13
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 37/96)
    (_dl : 35/96 ≤ d) (_du : d ≤ 71/192)
    (_vl : 1/96 ≤ h-d) (_vu : h-d ≤ 1/48)
    (_wl : 71/96 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valh186 := line186 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh186 := sub_nonneg.mpr valh186
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv128 := line128 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw319 := line319 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs128_319 : 0 ≤ s-(d+((4*(h-d)+1/32)+(17/4-5*(h+d)))/2) := by
    linarith only [hs,valv128,valw319]
  have xwu := sub_nonneg.mpr _wu
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs145_319 : 0 ≤ s-(d+((6*(h-d))+(17/4-5*(h+d)))/2) := by
    linarith only [hs,valv145,valw319]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh186,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xs128_319,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu xh186,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_ml xh186,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xh186,
    mul_nonneg _r.p_tl xs128_319,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_uv xs145_319,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x14
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 19/48)
    (_dl : 17/48 ≤ d) (_du : d ≤ 35/96)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 35/48 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh254 := line254 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh254 := sub_nonneg.mpr valh254
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw161 := line161 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs56_161 : 0 ≤ s-(d+((3*(h-d)+1/16)+(7/2-4*(h+d)))/2) := by
    linarith only [hs,valv56,valw161]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhu xh254,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh254,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _r.p_tl,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh254,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xh254,
    mul_nonneg _r.p_tl xs56_161,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x15
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 1/24 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_32 : 0 ≤ s-(d+((4*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv25,valw32]
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs22_32 : 0 ≤ s-(d+((2*(h-d)+1/8)+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv22,valw32]
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs56_32 : 0 ≤ s-(d+((3*(h-d)+1/16)+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv56,valw32]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_tl,
    _r.p_m,
    _r.p_N,
    xs25_32,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_ml,
    mul_nonneg _r.p_d3 xs25_32,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs22_32,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_N xs25_32,
    mul_nonneg _r.p_tl xs22_32,
    mul_nonneg _r.p_tv xs25_32,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xh9,
    mul_nonneg _p.p_br xs22_32,
    mul_nonneg _p.p_br xs56_32,
    mul_nonneg xh9 xs25_32,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x16
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 73/192)
    (_dl : 143/384 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/192)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 145/192) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw160 := line160 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_160 : 0 ≤ s-(d+((6*(h-d))+(2*(h+d)-1))/2) := by
    linarith only [hs,valv145,valw160]
  have xwl := sub_nonneg.mpr _wl
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhl xvu,
    mul_nonneg xdu xvu,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_uv,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xs145_160,
    mul_nonneg xwl _r.p_tl,
    mul_nonneg xwl _r.p_ul,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl _r.p_joint,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_hmin _r.p_l,
    mul_nonneg _r.p_hmax _r.p_N,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs145_160,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs145_160,
    mul_nonneg _r.p_tl xs145_160,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv _p.p_sb,
    _r.failed,
    j0,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell22x17
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 145/384 ≤ h) (_hu : h ≤ 73/192)
    (_dl : 71/192 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/192 ≤ h-d) (_vu : h-d ≤ 1/96)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 145/192) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valh469 := line469 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh469 := sub_nonneg.mpr valh469
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv269 := line269 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw160 := line160 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs269_160 : 0 ≤ s-(d+((5*(h-d)+1/64)+(2*(h+d)-1))/2) := by
    linarith only [hs,valv269,valw160]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl _r.p_d1,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xh469,
    xwl,
    mul_nonneg xwl _r.p_s0,
    mul_nonneg xwl _r.p_Nu,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_joint,
    mul_nonneg xwu xs269_160,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh469,
    mul_nonneg _r.p_N xs269_160,
    mul_nonneg _r.p_tl xs269_160,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x18
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 73/192 ≤ h) (_hu : h ≤ 37/96)
    (_dl : 71/192 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/192 ≤ h-d) (_vu : h-d ≤ 1/96)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 73/96) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valh289 := line289 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh289 := sub_nonneg.mpr valh289
  have valh469 := line469 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh469 := sub_nonneg.mpr valh469
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv269 := line269 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw160 := line160 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs269_160 : 0 ≤ s-(d+((5*(h-d)+1/64)+(2*(h+d)-1))/2) := by
    linarith only [hs,valv269,valw160]
  have valh186 := line186 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh186 := sub_nonneg.mpr valh186
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [xhl,
    mul_nonneg xvl _r.p_d1,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xh289,
    mul_nonneg xvu xh469,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl _p.p_sa,
    mul_nonneg xwu xs269_160,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh186,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xh186,
    mul_nonneg _r.p_tl xs269_160,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

end Frankl.QuarterFC
