module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 7
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x37
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 13/32)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 7/32)
    (_wl : 9/16 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwu := sub_nonneg.mpr _wu
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv48 := line48 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs48_40 : 0 ≤ s-(d+(((h-d)+5/16)+(5/8))/2) := by
    linarith only [hs,valv48,valw40]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  linarith only [mul_nonneg xhu xhu,
    mul_nonneg xhu xwu,
    mul_nonneg xhu _r.p_Nl,
    mul_nonneg xdl xwl,
    mul_nonneg xvu xvu,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xs48_40,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs48_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xh9 xs48_40,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay02x38
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 13/32 ≤ h) (_hu : h ≤ 27/64)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 7/32)
    (_wl : 19/32 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv48 := line48 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs48_21 : 0 ≤ s-(d+(((h-d)+5/16)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv48,valw21]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_N,
    xs48_21,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_d3 xs48_21,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 xs48_21,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs48_21,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_R xs48_21,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs48_21,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x39
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 13/32 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 13/64)
    (_vl : 7/32 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 19/32 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have valh69 := line69 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh69 := sub_nonneg.mpr valh69
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_21 : 0 ≤ s-(d+((3/4-(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv117,valw21]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xdl,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu xh69,
    mul_nonneg xwu _r.p_d2,
    mul_nonneg xwu _r.p_d3,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_sb,
    xs117_21,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _r.p_zless,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy9,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x40
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_40 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/8))/2) := by
    linarith only [hs,valv26,valw40]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl _ee,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_R,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _p.p_sa,
    mul_nonneg xwl _ee,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    xs26_40,
    mul_nonneg _r.p_d3 xs26_40,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs26_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs26_40,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs26_40,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs26_40 xs26_40,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x41
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 13/32 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 13/64 ≤ d) (_du : d ≤ 7/32)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 7/32)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 21/32) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv48 := line48 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs48_1 : 0 ≤ s-(d+(((h-d)+5/16)+((h+d)))/2) := by
    linarith only [hs,valv48,valw1]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl _r.p_m,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    xwl,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_N,
    xs48_1,
    mul_nonneg _r.p_d3 xs48_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs48_1,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs48_1,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs48_1,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs48_1 xs48_1,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x42
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 27/64 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 13/64)
    (_vl : 7/32 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 41/64) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw265 := line265 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_265 : 0 ≤ s-(d+((3/4-(h-d))+(2*(h+d)-5/8))/2) := by
    linarith only [hs,valv117,valw265]
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xvu,
    mul_nonneg xdl xh52,
    mul_nonneg xvl xs117_265,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu xh52,
    mul_nonneg xwl _r.p_s0,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_d2 xs117_265,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs117_265,
    mul_nonneg _r.p_ml xs117_265,
    mul_nonneg _r.p_m _r.p_zless,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_zbase xs117_265,
    mul_nonneg xs117_265 xs117_265,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy9,
    hz]

end Frankl.NearQuarter
