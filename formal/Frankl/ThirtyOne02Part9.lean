module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 9
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x49
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_1 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)))/2) := by
    linarith only [hs,valv9,valw1]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xdu,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xvl _r.p_d2,
    mul_nonneg xvl _r.p_d3,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _g.p_s2,
    _r.p_l,
    _r.p_N,
    _p.p_sb,
    xs9_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs9_1,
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
lemma pay02x50
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/8 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 3/8)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_40 : 0 ≤ s-(d+(((h-d)+1/4)+(5/8))/2) := by
    linarith only [hs,valv9,valw40]
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_d2,
    mul_nonneg xdu _r.p_d3,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvu _r.p_l,
    _r.p_l,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs9_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 xs9_40,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs9_40,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee xh52,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh52,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy9,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x51
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 23/48)
    (_dl : 3/16 ≤ d) (_du : d ≤ 5/24)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_1 : 0 ≤ s-(d+((3*(h-d)-1/4)+((h+d)))/2) := by
    linarith only [hs,valv11,valw1]
  have xwl := sub_nonneg.mpr _wl
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy9 := line9 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl xdl,
    mul_nonneg xdu xdu,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xvu _r.p_l,
    mul_nonneg xvu xs11_1,
    mul_nonneg xwl _ee,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    xs11_1,
    mul_nonneg xd0 _r.p_l,
    mul_nonneg xd0 xs11_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs11_1,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy9,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x52
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/16)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_15 : 0 ≤ s-(d+((2*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv6,valw15]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu _p.p_bz,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_Nu,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _p.p_sb,
    mul_nonneg xwu _p.p_bz,
    _r.p_N,
    xs6_15,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_d3 xs6_15,
    mul_nonneg _r.p_s0 xs6_15,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs6_15,
    mul_nonneg _r.p_ml xs6_15,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl _g.p_s2,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs6_15,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xs6_15,
    _r.failed,
    _p.regular,
    _r.raised,
    reflect,
    mul_nonneg _ee _r.p_um,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x53
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_1 : 0 ≤ s-(d+((1-(h-d))+((h+d)))/2) := by
    linarith only [hs,valv4,valw1]
  linarith only [xdu,
    _ee,
    _p.p_sb,
    xs4_1]

set_option maxHeartbeats 5000000 in
lemma pay02x54
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_15 : 0 ≤ s-(d+((1-(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv4,valw15]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xvl xh102,
    mul_nonneg xwu _r.p_zless,
    _ee,
    _p.p_sb,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs4_15,
    mul_nonneg _ee _p.p_sb,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xh102,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb _r.p_zless,
    mul_nonneg xh102 xs4_15,
    _r.high,
    valy6,
    hz]

end Frankl.NearQuarter
