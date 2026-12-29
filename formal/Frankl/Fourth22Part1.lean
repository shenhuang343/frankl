module

public import Frankl.FourthLines

/-!
# Large maximum and second interval, part 1
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell22x1
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 17/24) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_40 : 0 ≤ s-(d+((5*(h-d))+(5/8))/2) := by
    linarith only [hs,valv64,valw40]
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_15 : 0 ≤ s-(d+((5*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv64,valw15]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl xh4,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _p.p_sb,
    _r.p_ml,
    _r.p_N,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs64_40,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs64_40,
    mul_nonneg _r.p_tl xs64_40,
    mul_nonneg _p.p_sa xh4,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xh4,
    mul_nonneg _p.p_br xs64_15,
    mul_nonneg xh4 xs64_15,
    mul_nonneg xs64_40 xs64_40,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x2
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 17/48 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 35/48) : False := by
  have xdl := sub_nonneg.mpr _dl
  have valh155 := line155 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh155 := sub_nonneg.mpr valh155
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw32 := line32 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_32 : 0 ≤ s-(d+((5*(h-d))+(11/4-3*(h+d)))/2) := by
    linarith only [hs,valv64,valw32]
  have valw62 := line62 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_62 : 0 ≤ s-(d+((5*(h-d))+(21/16-(h+d)))/2) := by
    linarith only [hs,valv64,valw62]
  have valw142 := line142 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_142 : 0 ≤ s-(d+((5*(h-d))+(65/32-2*(h+d)))/2) := by
    linarith only [hs,valv64,valw142]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl xh155,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xh155,
    _r.p_ml,
    _r.p_N,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs64_32,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 xs64_32,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs64_62,
    mul_nonneg _r.p_tl xs64_32,
    mul_nonneg _r.p_tl xs64_62,
    mul_nonneg _r.p_um xs64_32,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xh155,
    mul_nonneg _p.p_br xs64_62,
    mul_nonneg _p.p_br xs64_142,
    mul_nonneg _r.p_joint xs64_32,
    mul_nonneg xs64_62 xs64_62,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x3
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 17/48 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 35/96)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/48)
    (_wl : 17/24 ≤ h+d) (_wu : h+d ≤ 35/48) : False := by
  have xdl := sub_nonneg.mpr _dl
  have valh155 := line155 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh155 := sub_nonneg.mpr valh155
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw62 := line62 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_62 : 0 ≤ s-(d+((6*(h-d))+(21/16-(h+d)))/2) := by
    linarith only [hs,valv145,valw62]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl xh155,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu xs145_62,
    _r.p_ml,
    _r.p_N,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs145_62,
    mul_nonneg _r.p_tl xs145_62,
    mul_nonneg _r.p_tv _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh155,
    mul_nonneg xs145_62 xs145_62,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x4
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 35/96 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 35/96)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/48)
    (_wl : 35/48 ≤ h+d) (_wu : h+d ≤ 71/96) : False := by
  have xdl := sub_nonneg.mpr _dl
  have valh86 := line86 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh86 := sub_nonneg.mpr valh86
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw142 := line142 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_142 : 0 ≤ s-(d+((6*(h-d))+(65/32-2*(h+d)))/2) := by
    linarith only [hs,valv145,valw142]
  have valw161 := line161 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_161 : 0 ≤ s-(d+((6*(h-d))+(7/2-4*(h+d)))/2) := by
    linarith only [hs,valv145,valw161]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl xh86,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xh86,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs145_142,
    mul_nonneg _r.p_tl xs145_142,
    mul_nonneg _r.p_tl xs145_161,
    mul_nonneg _r.p_tv _p.p_sb,
    mul_nonneg _r.p_uv xs145_161,
    mul_nonneg _r.p_um xs145_161,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh86,
    mul_nonneg xs145_142 xs145_142,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x5
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 35/96 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 35/96 ≤ d) (_du : d ≤ 71/192)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/96)
    (_wl : 35/48 ≤ h+d) (_wu : h+d ≤ 71/96) : False := by
  have xdl := sub_nonneg.mpr _dl
  have valh86 := line86 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh86 := sub_nonneg.mpr valh86
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw142 := line142 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_142 : 0 ≤ s-(d+((6*(h-d))+(65/32-2*(h+d)))/2) := by
    linarith only [hs,valv145,valw142]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl xh86,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwl xh86,
    mul_nonneg xwu xwu,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_d1 _r.p_uv,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs145_142,
    mul_nonneg _r.p_tl xs145_142,
    mul_nonneg _r.p_tv _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh86,
    mul_nonneg xs145_142 xs145_142,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

set_option maxHeartbeats 4000000 in
lemma cell22x6
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 71/192 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 35/96 ≤ d) (_du : d ≤ 71/192)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/96)
    (_wl : 71/96 ≤ h+d) (_wu : h+d ≤ 143/192) : False := by
  have xdl := sub_nonneg.mpr _dl
  have valh86 := line86 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh86 := sub_nonneg.mpr valh86
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv145 := line145 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw296 := line296 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_296 : 0 ≤ s-(d+((6*(h-d))+(177/64-3*(h+d)))/2) := by
    linarith only [hs,valv145,valw296]
  have valw319 := line319 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs145_319 : 0 ≤ s-(d+((6*(h-d))+(17/4-5*(h+d)))/2) := by
    linarith only [hs,valv145,valw319]
  have j0 := _g.slice
  unfold nextScale at j0
  linarith only [mul_nonneg xdl xh86,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _p.p_sa,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xh86,
    _r.p_ml,
    _r.p_N,
    _r.p_um,
    mul_nonneg _r.p_d1 _r.p_l,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_N xs145_296,
    mul_nonneg _r.p_tl xs145_296,
    mul_nonneg _r.p_tl xs145_319,
    mul_nonneg _r.p_tv _p.p_sb,
    mul_nonneg _r.p_uv xs145_319,
    mul_nonneg _r.p_um xs145_319,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh86,
    mul_nonneg xs145_319 xs145_319,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    j0]

end Frankl.QuarterFC
