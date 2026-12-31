module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and first interval, part 2
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay01x7
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 59/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb25 : 0 ≤ s-d-((4*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv25,mid]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have billc := _c.outer
  unfold firstScale at billc
  linarith only [mul_nonneg xhu _g.p_s2,
    mul_nonneg xvu _g.p_s2,
    xwu,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_e,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    xb25,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xh6,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _r.p_e,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_m xh6,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_Nl xb25,
    mul_nonneg _side _r.p_e,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side _g.p_s2,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh6,
    mul_nonneg _p.p_sb xb25,
    mul_nonneg xh6 xb25,
    mul_nonneg xb25 xb25,
    _r.failed,
    billc,
    _r.raised,
    _r.lowF,
    mul_nonneg _ee _r.p_um,
    _g.second,
    _g.pairs]

set_option maxHeartbeats 5000000 in
lemma pay01x8
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 3/16 ≤ d) (_du : d ≤ 13/64)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 3/32)
    (_wl : 7/16 ≤ h+d) (_wu : h+d ≤ 15/32) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv65 := line65 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw60 := line60 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs65_60 : 0 ≤ s-(d+((3*(h-d)+1/16)+(17/16-(h+d)))/2) := by
    linarith only [hs,valv65,valw60]
  linarith only [xvl,
    xwu,
    _ee,
    _p.p_sb,
    xs65_60]

set_option maxHeartbeats 5000000 in
lemma pay01x9
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 17/64 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 3/32)
    (_wl : 15/32 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv65 := line65 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb65 : 0 ≤ s-d-((3*(h-d)+1/16)+(5/8))/2 := by
    linarith only [hs,valv65,mid]
  have valw31 := line31 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs65_31 : 0 ≤ s-(d+((3*(h-d)+1/16)+(2-3*(h+d)))/2) := by
    linarith only [hs,valv65,valw31]
  have valh74 := line74 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh74 := sub_nonneg.mpr valh74
  linarith only [xvl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xvl _r.p_zless,
    mul_nonneg xwu _r.p_s1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _ee,
    xb65,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb65,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xs65_31,
    mul_nonneg _r.p_N xh74,
    mul_nonneg _r.p_Nl xb65,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh74,
    mul_nonneg xh74 xb65,
    mul_nonneg xs65_31 xb65,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.second]

set_option maxHeartbeats 5000000 in
lemma pay01x10
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 9/32 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 15/32 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb22 : 0 ≤ s-d-((2*(h-d)+1/8)+(5/8))/2 := by
    linarith only [hs,valv22,mid]
  have valh28 := line28 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh28 := sub_nonneg.mpr valh28
  linarith only [mul_nonneg xhl _r.p_zless,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xvl _r.p_zless,
    mul_nonneg xwu _r.p_s1,
    _r.p_l,
    _r.p_N,
    _ee,
    xb22,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xb22,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb22,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xh28,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xb22,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xh28 xb22,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay01x11
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 3/8 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw4 := line4 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_4 : 0 ≤ s-(d+(((h-d)+1/4)+(1-(h+d)))/2) := by
    linarith only [hs,valv7,valw4]
  linarith only [xdu,
    _ee,
    _p.p_sb,
    xs7_4]

set_option maxHeartbeats 5000000 in
lemma pay01x12
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/4 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  linarith only [xdu,
    _ee,
    _p.p_sb,
    xs3_3]

end Frankl.NearQuarter
