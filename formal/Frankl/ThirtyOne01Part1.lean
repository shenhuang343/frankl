module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and first interval, part 1
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay01x1
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 15/128 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 31/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  linarith only [xdu,
    xvl,
    _ee,
    _p.p_sb,
    xs7_3]

set_option maxHeartbeats 5000000 in
lemma pay01x2
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 7/128 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 47/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw4 := line4 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_4 : 0 ≤ s-(d+((2*(h-d)+1/8)+(1-(h+d)))/2) := by
    linarith only [hs,valv22,valw4]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xdu _r.p_d3,
    mul_nonneg xdu _r.p_Nl,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvl _r.p_s1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs22_4,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs22_4,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xh6,
    mul_nonneg _r.p_R _p.p_sb,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_Nl xs22_4,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh6,
    mul_nonneg _g.p_s2 xs22_4,
    mul_nonneg xh6 xs22_4,
    _r.failed,
    _g.second,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy9,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay01x3
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 1/4)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 3/128 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 55/128 ≤ h+d) (_wu : h+d ≤ 15/32) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh78 := line78 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh78 := sub_nonneg.mpr valh78
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw60 := line60 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs56_60 : 0 ≤ s-(d+((3*(h-d)+1/16)+(17/16-(h+d)))/2) := by
    linarith only [hs,valv56,valw60]
  linarith only [xhu,
    mul_nonneg xhu _g.p_s2,
    mul_nonneg xhu xh78,
    xwu,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xs56_60,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs56_60,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs56_60,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xs56_60,
    mul_nonneg _r.p_Nl xs56_60,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_sb,
    mul_nonneg _r.p_e xs56_60,
    mul_nonneg _ee _r.p_zless,
    mul_nonneg xs56_60 xs56_60,
    _r.failed,
    _g.second,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay01x4
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 17/64)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/32 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 7/16 ≤ h+d) (_wu : h+d ≤ 15/32) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw60 := line60 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs56_60 : 0 ≤ s-(d+((3*(h-d)+1/16)+(17/16-(h+d)))/2) := by
    linarith only [hs,valv56,valw60]
  have valh79 := line79 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh79 := sub_nonneg.mpr valh79
  linarith only [mul_nonneg xvu _r.p_zless,
    xwu,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs56_60,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xh79,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_m xh79,
    mul_nonneg _r.p_z xs56_60,
    mul_nonneg _r.p_N xh79,
    mul_nonneg _r.p_Nl xs56_60,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_e _p.p_sb,
    mul_nonneg _ee _r.p_zless,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh79,
    mul_nonneg _p.p_sb xs56_60,
    mul_nonneg _g.p_s2 xs56_60,
    mul_nonneg xh79 xs56_60,
    _r.failed,
    _g.second,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay01x5
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 13/64 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/32 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 15/32 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb56 : 0 ≤ s-d-((3*(h-d)+1/16)+(5/8))/2 := by
    linarith only [hs,valv56,mid]
  have valw31 := line31 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs56_31 : 0 ≤ s-(d+((3*(h-d)+1/16)+(2-3*(h+d)))/2) := by
    linarith only [hs,valv56,valw31]
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  linarith only [xdu,
    mul_nonneg xdu _r.p_d3,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xwu _r.p_s1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xb56,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb56,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xs56_31,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_Nl xb56,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _ee,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh11,
    mul_nonneg _p.p_sb xs56_31,
    mul_nonneg xh11 xb56,
    mul_nonneg xs56_31 xb56,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.second]

set_option maxHeartbeats 5000000 in
lemma pay01x6
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 59/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb25 : 0 ≤ s-d-((4*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv25,mid]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  linarith only [mul_nonneg xhu _g.p_s2,
    xwu,
    mul_nonneg xwu _r.p_s0,
    mul_nonneg xwu _r.p_e,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xb25,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xh6,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_m xh6,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xb25,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh6,
    mul_nonneg _g.p_s2 xb25,
    mul_nonneg xh6 xb25,
    _r.high,
    _r.lowF,
    _r.failed,
    _r.capR,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _g.second,
    _g.pairs]

end Frankl.NearQuarter
