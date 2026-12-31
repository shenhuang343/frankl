module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 8
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x43
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 27/64 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 13/64 ≤ d) (_du : d ≤ 7/32)
    (_vl : 7/32 ≤ h-d) (_vu : h-d ≤ 15/64)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 21/32) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv132 := line132 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs132_1 : 0 ≤ s-(d+((17/32)+((h+d)))/2) := by
    linarith only [hs,valv132,valw1]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [xdl,
    mul_nonneg xdl _r.p_s1,
    mul_nonneg xdl _r.p_Nl,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _r.p_zless,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_N,
    xs132_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs132_1,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 xs132_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs132_1,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs132_1,
    mul_nonneg _r.p_Nl xs132_1,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs132_1,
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
lemma pay02x44
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 13/32 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/4)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 7/32)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv48 := line48 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs48_40 : 0 ≤ s-(d+(((h-d)+5/16)+(5/8))/2) := by
    linarith only [hs,valv48,valw40]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [xdl,
    mul_nonneg xdl _r.p_s1,
    mul_nonneg xdl _r.p_Nl,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xwl _p.p_sa,
    mul_nonneg xwl _r.p_zbase,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    xs48_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs48_40,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs48_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs48_40,
    mul_nonneg _r.p_Nl xs48_40,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs48_40,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs48_40 xs48_40,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x45
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 3/16 ≤ d) (_du : d ≤ 5/24)
    (_vl : 11/48 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xwl := sub_nonneg.mpr _wl
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv78 := line78 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs78_1 : 0 ≤ s-(d+((1-2*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv78,valw1]
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xdl xwl,
    mul_nonneg xvl xs78_1,
    mul_nonneg xvu xwl,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _p.p_sb,
    mul_nonneg xwl _ee,
    mul_nonneg xwu xwu,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    mul_nonneg _r.p_d2 xs78_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs78_1,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs78_1,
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
    hz,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay02x46
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 5/24 ≤ d) (_du : d ≤ 11/48)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 31/48 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv117 := line117 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs117_1 : 0 ≤ s-(d+((3/4-(h-d))+((h+d)))/2) := by
    linarith only [hs,valv117,valw1]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhu _r.p_Nl,
    xdl,
    mul_nonneg xdl _r.p_s1,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu xh19,
    mul_nonneg xwu _p.p_sb,
    mul_nonneg xwu xh19,
    _r.p_l,
    _r.p_N,
    xs117_1,
    mul_nonneg _r.p_d2 _r.p_m,
    mul_nonneg _r.p_d3 xs117_1,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 xs117_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs117_1,
    mul_nonneg _r.p_ml xs117_1,
    mul_nonneg _r.p_l _r.p_zless,
    mul_nonneg _r.p_Nl xs117_1,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs117_1,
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
lemma pay02x47
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xdu _p.p_bz,
    mul_nonneg xvu _r.p_s0,
    mul_nonneg xvu _r.p_R,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xvu _ee,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _p.p_sb,
    mul_nonneg xwu _p.p_bz,
    _r.p_N,
    xs3_15,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_d3 xs3_15,
    mul_nonneg _r.p_s0 xs3_15,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_15,
    mul_nonneg _r.p_ml xs3_15,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs3_15,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xs3_15,
    _r.failed,
    _p.regular,
    _r.raised,
    reflect,
    mul_nonneg _ee _r.p_um,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x48
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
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
    mul_nonneg xvl _r.p_d3,
    mul_nonneg xvl _r.p_s1,
    _ee,
    _p.p_sb,
    mul_nonneg _r.p_d2 xs3_1,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xh4,
    mul_nonneg _p.p_sa xs3_1,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _p.p_sb _r.p_zless,
    mul_nonneg _r.p_zless xs3_1,
    _r.high,
    valy6,
    hz]

end Frankl.NearQuarter
