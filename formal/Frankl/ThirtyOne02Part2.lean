module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 2
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x7
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 7/32 ≤ d) (_du : d ≤ 15/64)
    (_vl : 1/32 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 15/32 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb56 : 0 ≤ s-d-((3*(h-d)+1/16)+(3/2-4*d))/2 := by
    linarith only [hs,valv56,mid]
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvu _r.p_tv,
    xwu,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _p.p_sa,
    mul_nonneg xwu xh11,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xb56,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xb56,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xh11,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_Nl xb56,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xb56,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xh11 xb56,
    mul_nonneg xb56 xb56,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x8
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 3/32)
    (_wl : 7/16 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv65 := line65 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw52 := line52 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs65_52 : 0 ≤ s-(d+((3*(h-d)+1/16)+(3/2-2*(h+d)))/2) := by
    linarith only [hs,valv65,valw52]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xhu,
    mul_nonneg xhu _r.p_Nl,
    mul_nonneg xhu _p.p_sb,
    mul_nonneg xhu _g.p_s2,
    mul_nonneg xdu xvl,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _r.p_tl _p.p_sa,
    mul_nonneg _p.p_sa _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _ee,
    mul_nonneg _ee _side,
    mul_nonneg _ee xs65_52,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs65_52 xs65_52,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _p.regular,
    valy19,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x9
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 3/32)
    (_wl : 7/16 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv65 := line65 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw52 := line52 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs65_52 : 0 ≤ s-(d+((3*(h-d)+1/16)+(3/2-2*(h+d)))/2) := by
    linarith only [hs,valv65,valw52]
  have valh11 := line11 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh11 := sub_nonneg.mpr valh11
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [xhu,
    mul_nonneg xhu _r.p_Nl,
    mul_nonneg xhu _p.p_sa,
    mul_nonneg xhu _g.p_s2,
    mul_nonneg xdu xvl,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _side,
    mul_nonneg xvu xs65_52,
    mul_nonneg xwu xwu,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xh11,
    mul_nonneg _r.p_l xs65_52,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_N xh11,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xh11,
    mul_nonneg _side xs65_52,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy19,
    hz,
    billc,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x10
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 9/32 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 15/32 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xdl := sub_nonneg.mpr _dl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb22 : 0 ≤ s-d-((2*(h-d)+1/8)+(5/8))/2 := by
    linarith only [hs,valv22,mid]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh28 := line28 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh28 := sub_nonneg.mpr valh28
  have valw31 := line31 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_31 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2-3*(h+d)))/2) := by
    linarith only [hs,valv22,valw31]
  have billd := _c.inner
  unfold nextScale at billd
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu xvu,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwu _r.p_s1,
    _r.p_m,
    _r.p_N,
    xb22,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_d2 xb22,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xh28,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m xs22_31,
    mul_nonneg _r.p_N xh28,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xb22,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_zless xb22,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billd,
    valy19,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x11
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 3/8 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw4 := line4 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_4 : 0 ≤ s-(d+(((h-d)+1/4)+(1-(h+d)))/2) := by
    linarith only [hs,valv7,valw4]
  have xvu := sub_nonneg.mpr _vu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhu _p.p_sb,
    mul_nonneg xdu xdu,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl xwu,
    mul_nonneg xvl xs7_4,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xwu _r.p_s1,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _ee,
    _r.p_N,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee xs7_4,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.high,
    valy9,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay02x12
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/4 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xvl xvu,
    xvl,
    mul_nonneg xvl _r.p_d3,
    mul_nonneg xvl _r.p_s0,
    mul_nonneg xwl _p.p_sb,
    mul_nonneg xwu _r.p_zless,
    _ee,
    _p.p_sb,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs3_3,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _p.p_sb _r.p_zless,
    _r.high,
    valy6,
    hz]

end Frankl.NearQuarter
