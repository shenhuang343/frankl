module

public import Frankl.FourthLines

/-!
# Large maximum and second interval, part 2
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell22x7
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 71/192 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 71/192 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/192)
    (_wl : 71/96 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw319 := line319 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_319 : 0 ≤ s-(d+((6*(h-d))+(17/4-5*(h+d)))/2) := by
    linarith only [hs,valv145,valw319]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhl _r.p_uv,
    mul_nonneg xhu xvu,
    mul_nonneg xhu _r.p_tl,
    mul_nonneg xhu _p.p_sb,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl xvl,
    mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_uv,
    mul_nonneg xvu _r.p_ml,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xs145_319,
    _r.p_N,
    mul_nonneg _r.p_hmin _r.p_l,
    mul_nonneg _r.p_hmax _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xs145_319,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_tl _p.p_sa,
    mul_nonneg _r.p_tl xs145_319,
    mul_nonneg _r.p_tu _p.p_sb,
    _r.failed,
    j0,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell22x8
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 19/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh254 := line254 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh254 := sub_nonneg.mpr valh254
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_32 : 0 ≤ s-(d+((5*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv64,valw32]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhu xh254,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh254,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_tl,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xs64_32,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_ml xh254,
    mul_nonneg _r.p_R xs64_32,
    mul_nonneg _r.p_N xh254,
    mul_nonneg _r.p_tl xs64_32,
    mul_nonneg _r.p_uv xs64_32,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x9
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 37/96)
    (_dl : 17/48 ≤ d) (_du : d ≤ 35/96)
    (_vl : 1/96 ≤ h-d) (_vu : h-d ≤ 1/48)
    (_wl : 35/48 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw161 := line161 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_161 : 0 ≤ s-(d+((6*(h-d))+(7/2-4*(h+d)))/2) := by
    linarith only [hs,valv145,valw161]
  have xvu := sub_nonneg.mpr _vu
  have valh186 := line186 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh186 := sub_nonneg.mpr valh186
  have xwl := sub_nonneg.mpr _wl
  have valv128 := line128 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs128_161 : 0 ≤ s-(d+((4*(h-d)+1/32)+(7/2-4*(h+d)))/2) := by
    linarith only [hs,valv128,valw161]
  have xwu := sub_nonneg.mpr _wu
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl xs145_161,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh186,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xs128_161,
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
    mul_nonneg _r.p_tl xs145_161,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_uv xs145_161,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x10
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 73/192)
    (_dl : 35/96 ≤ d) (_du : d ≤ 71/192)
    (_vl : 1/192 ≤ h-d) (_vu : h-d ≤ 1/96)
    (_wl : 71/96 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv269 := line269 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw319 := line319 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs269_319 : 0 ≤ s-(d+((5*(h-d)+1/64)+(17/4-5*(h+d)))/2) := by
    linarith only [hs,valv269,valw319]
  have xhu := sub_nonneg.mpr _hu
  have valh186 := line186 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh186 := sub_nonneg.mpr valh186
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhl xs269_319,
    mul_nonneg xhu xh186,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh186,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xs269_319,
    mul_nonneg xwu _r.p_tl,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_ml xh186,
    mul_nonneg _r.p_N xh186,
    mul_nonneg _r.p_tl xs269_319,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_uv xs269_319,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x11
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 145/384)
    (_dl : 71/192 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/192)
    (_wl : 143/192 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvu := sub_nonneg.mpr _vu
  have xdl := sub_nonneg.mpr _dl
  have valh186 := line186 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh186 := sub_nonneg.mpr valh186
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw319 := line319 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_319 : 0 ≤ s-(d+((6*(h-d))+(17/4-5*(h+d)))/2) := by
    linarith only [hs,valv145,valw319]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhl xvu,
    mul_nonneg xhl _r.p_uv,
    mul_nonneg xhl _r.p_joint,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl xh186,
    mul_nonneg xdu xvu,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_uv,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xs145_319,
    _r.p_N,
    mul_nonneg _r.p_hmin _r.p_l,
    mul_nonneg _r.p_hmax _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_ml _r.p_tl,
    mul_nonneg _r.p_ml _r.p_ul,
    mul_nonneg _r.p_ml _r.p_joint,
    mul_nonneg _r.p_ml xs145_319,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_tl xh186,
    mul_nonneg _r.p_tl xs145_319,
    mul_nonneg _r.p_tu _p.p_sb,
    _r.failed,
    j0,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell22x12
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 3/8 ≤ h) (_hu : h ≤ 73/192)
    (_dl : 71/192 ≤ d) (_du : d ≤ 143/384)
    (_vl : 1/192 ≤ h-d) (_vu : h-d ≤ 1/96)
    (_wl : 143/192 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh186 := line186 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh186 := sub_nonneg.mpr valh186
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv269 := line269 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw319 := line319 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs269_319 : 0 ≤ s-(d+((5*(h-d)+1/64)+(17/4-5*(h+d)))/2) := by
    linarith only [hs,valv269,valw319]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xhu xh186,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _p.p_sa,
    mul_nonneg xvu xh186,
    mul_nonneg xwl _r.p_uv,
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
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_ml xh186,
    mul_nonneg _r.p_N xh186,
    mul_nonneg _r.p_tl xs269_319,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_uv xs269_319,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

end Frankl.QuarterFC
