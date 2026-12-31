module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and second interval, part 10
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay02x55
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv9,valw3]
  have xvu := sub_nonneg.mpr _vu
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv9,valw15]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_17 : 0 ≤ s-(d+(((h-d)+1/4)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv9,valw17]
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl _ee,
    mul_nonneg xhu _r.p_l,
    mul_nonneg xdu _p.p_sb,
    mul_nonneg xdu _p.p_bz,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvl xs9_3,
    mul_nonneg xvu xs9_15,
    _r.p_N,
    xs9_15,
    mul_nonneg _r.p_d2 xs9_3,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs9_15,
    mul_nonneg _r.p_ml xs9_3,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_l _p.p_sb,
    mul_nonneg _r.p_m xs9_3,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_N xs9_15,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs9_3,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv xs9_15,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _p.p_br,
    mul_nonneg _ee xs9_15,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _g.p_s2,
    mul_nonneg _p.p_br xs9_17,
    mul_nonneg _g.p_s2 xs9_3,
    mul_nonneg xh102 xs9_15,
    _r.failed,
    _p.regular,
    _r.raised,
    reflect,
    mul_nonneg _ee _r.p_um,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x56
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/6)
    (_vl : 5/12 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv52 := line52 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs52_15 : 0 ≤ s-(d+((3/2-2*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv52,valw15]
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs52_3 : 0 ≤ s-(d+((3/2-2*(h-d))+(1/2))/2) := by
    linarith only [hs,valv52,valw3]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xdu,
    mul_nonneg xvl xh1,
    mul_nonneg xvu _p.p_sb,
    _ee,
    _p.p_sb,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s1 _g.p_s2,
    mul_nonneg _r.p_s1 _r.p_zless,
    mul_nonneg _r.p_s1 xs52_15,
    mul_nonneg _p.p_sa xs52_3,
    mul_nonneg _ee _g.p_s2,
    mul_nonneg _ee xh1,
    mul_nonneg _r.p_zless xs52_3,
    _r.high,
    valy6,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay02x57
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_3 : 0 ≤ s-(d+((1-(h-d))+(1/2))/2) := by
    linarith only [hs,valv4,valw3]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl xhl,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xhl _p.p_br,
    mul_nonneg xdl xdl,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tu,
    _r.p_N,
    _r.p_Nl,
    xs4_3,
    mul_nonneg xd0 _r.p_um,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _p.p_bz,
    mul_nonneg _r.p_ml xs4_3,
    mul_nonneg _r.p_N _g.p_s2,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _r.p_tl xs4_3,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _p.p_br,
    mul_nonneg _ee xh1,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xh1,
    mul_nonneg _p.p_br xh21,
    mul_nonneg _p.p_br xs4_3,
    mul_nonneg xh1 xs4_3,
    _r.floor,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy4,
    hz,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay02x58
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_10 : 0 ≤ s-(d+((1-(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv4,valw10]
  linarith only [_r.p_s1,
    xh1,
    xs4_10]

set_option maxHeartbeats 5000000 in
lemma pay02x59
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/2 ≤ h-d) (_vu : h-d ≤ 2/3)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xvl := sub_nonneg.mpr _vl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xvl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xvl xh1,
    mul_nonneg xwl _p.p_sb,
    _r.p_s1,
    _ee,
    _p.p_sb,
    mul_nonneg _r.p_d2 _r.p_s1,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 _g.p_s2,
    mul_nonneg _r.p_s1 _r.p_zless,
    mul_nonneg _ee _g.p_s2,
    _r.high,
    valy6,
    hz]

end Frankl.NearQuarter
