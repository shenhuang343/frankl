module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 1
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x1
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 15/128 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 31/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  have valh13 := line13 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh13 := sub_nonneg.mpr valh13
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    xvl,
    mul_nonneg xvl _r.p_d3,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xwl _p.p_sb,
    _ee,
    _p.p_sb,
    mul_nonneg _r.p_d3 _ee,
    mul_nonneg _r.p_s1 _ee,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs7_3,
    mul_nonneg _p.p_sb _r.p_zless,
    mul_nonneg _r.p_zless xh13,
    _r.high,
    valy6,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x2
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 7/128 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 47/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv22 := line22 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw4 := line4 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs22_4 : 0 ≤ s-(d+((2*(h-d)+1/8)+(1-(h+d)))/2) := by
    linarith only [hs,valv22,valw4]
  have xwu := sub_nonneg.mpr _wu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xvl,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_m,
    mul_nonneg xvu _ee,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xvu xs22_4,
    mul_nonneg xwl _p.p_sb,
    mul_nonneg xwu _r.p_zbase,
    _r.p_m,
    _r.p_N,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg xd0 _p.p_sb,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m _ee,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee xh6,
    mul_nonneg _ee xs22_4,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs22_4,
    mul_nonneg xs22_4 xs22_4,
    _r.high,
    valy9,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay02x3
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 3/128 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 55/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw52 := line52 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs56_52 : 0 ≤ s-(d+((3*(h-d)+1/16)+(3/2-2*(h+d)))/2) := by
    linarith only [hs,valv56,valw52]
  have xwu := sub_nonneg.mpr _wu
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu xwl,
    xvu,
    mul_nonneg xvu xs56_52,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _p.p_az,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xh6,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _r.p_tl _p.p_sa,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa _r.p_zbase,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy19,
    hz,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x4
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 3/128 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 55/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv56 := line56 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw52 := line52 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs56_52 : 0 ≤ s-(d+((3*(h-d)+1/16)+(3/2-2*(h+d)))/2) := by
    linarith only [hs,valv56,valw52]
  have xwu := sub_nonneg.mpr _wu
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have billk := _o.outer
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy19 := line19 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu _side,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xs56_52,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_d3,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _side,
    mul_nonneg xwu _p.p_az,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l xs56_52,
    mul_nonneg _r.p_m xh6,
    mul_nonneg _r.p_N xh6,
    mul_nonneg _side xs56_52,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    _r.failed,
    billk,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy19,
    hz,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay02x5
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 31/128 ≤ h) (_hu : h ≤ 1/4)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 59/128 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw31 := line31 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_31 : 0 ≤ s-(d+((5*(h-d))+(2-3*(h+d)))/2) := by
    linarith only [hs,valv64,valw31]
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb64 : 0 ≤ s-d-((5*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv64,mid]
  have billc := _c.outer
  unfold nextScale at billc
  linarith only [xhu,
    mul_nonneg xhu _r.p_s0,
    mul_nonneg xhu _r.p_Nl,
    mul_nonneg xhu _p.p_sb,
    mul_nonneg xhu _g.p_s2,
    mul_nonneg xhu xs64_31,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xvu _g.p_s2,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_tl,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sa,
    mul_nonneg _r.p_m _g.p_s2,
    mul_nonneg _r.p_m xb64,
    mul_nonneg _r.p_N xb64,
    mul_nonneg _r.p_tl _g.p_s2,
    mul_nonneg _r.p_tl xb64,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _ee xs64_31,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xb64,
    _r.high,
    _r.lowF,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.capR,
    _g.second,
    _g.pairs]

set_option maxHeartbeats 5000000 in
lemma pay02x6
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/4 ≤ h) (_hu : h ≤ 17/64)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/4)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 15/32 ≤ h+d) (_wu : h+d ≤ 1/2) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have valh79 := line79 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh79 := sub_nonneg.mpr valh79
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_right (by linarith only [_dl] : 3/2-4*d ≤ (5:ℝ)/8)] at mid
  have xb64 : 0 ≤ s-d-((5*(h-d))+(3/2-4*d))/2 := by
    linarith only [hs,valv64,mid]
  have billk := _o.outer
  linarith only [mul_nonneg xhu _g.p_s2,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu xh79,
    xwu,
    mul_nonneg xwu _r.p_s0,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _g.p_s2,
    mul_nonneg xwu xb64,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xh79,
    mul_nonneg _r.p_l xb64,
    mul_nonneg _r.p_m xh79,
    mul_nonneg _r.p_m xb64,
    mul_nonneg _r.p_N xh79,
    mul_nonneg _r.p_tl xb64,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    billk,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _r.capR,
    _n.reduced,
    _g.pairs]

end Frankl.NearQuarter
