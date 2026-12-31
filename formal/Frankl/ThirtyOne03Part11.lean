module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and third interval, part 11
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay03x61
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv9 := line9 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv9,valw3]
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs9_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv9,valw15]
  have xwu := sub_nonneg.mpr _wu
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  have billd := _c.inner
  linarith only [mul_nonneg xhl xhu,
    mul_nonneg xhl _r.p_e,
    mul_nonneg xhl xs9_3,
    mul_nonneg xdl xdl,
    mul_nonneg xdl _r.p_l,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _ee,
    mul_nonneg xdu _side,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _side,
    mul_nonneg xvu xs9_15,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs9_15,
    mul_nonneg _r.p_ml xs9_3,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_N xs9_15,
    mul_nonneg _side xs9_3,
    mul_nonneg _p.p_sa xs9_15,
    mul_nonneg _p.p_az xs9_3,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    mul_nonneg _r.p_zbase xs9_15,
    mul_nonneg xh102 xs9_15,
    _r.high,
    reflect,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay03x62
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/6)
    (_vl : 5/12 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvu := sub_nonneg.mpr _vu
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv52 := line52 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs52_3 : 0 ≤ s-(d+((3/2-2*(h-d))+(1/2))/2) := by
    linarith only [hs,valv52,valw3]
  have xvl := sub_nonneg.mpr _vl
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs52_15 : 0 ≤ s-(d+((3/2-2*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv52,valw15]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl xvu,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xdu xs52_3,
    mul_nonneg xvl _r.p_s1,
    _r.p_N,
    _r.p_Nl,
    _ee,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_zless,
    mul_nonneg _r.p_s1 xs52_15,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_ml xs52_3,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa xs52_3,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee xh1,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs52_3 xs52_3,
    _r.high,
    valy6,
    hz,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF]

set_option maxHeartbeats 5000000 in
lemma pay03x63
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_17 : 0 ≤ s-(d+((1-(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv4,valw17]
  have xd0 : 0 ≤ d := by linarith only [_dl,_du]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xdl xdl,
    mul_nonneg xdl xh1,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xdu xs4_17,
    _r.p_N,
    _r.p_Nl,
    _p.p_sa,
    _p.p_ar,
    mul_nonneg xd0 _r.p_um,
    mul_nonneg xd0 _side,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _p.p_az,
    mul_nonneg _r.p_s1 xs4_17,
    mul_nonneg _r.p_ml xs4_17,
    mul_nonneg _r.p_R _p.p_sa,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _p.p_sa _g.p_s2,
    mul_nonneg _r.p_e _p.p_ar,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_ar _r.p_zless,
    mul_nonneg xh1 xh1,
    _r.high,
    _r.lowF,
    _r.floor,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    valy4,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x64
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_17 : 0 ≤ s-(d+((1-(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv4,valw17]
  have xvl := sub_nonneg.mpr _vl
  have billd := _c.inner
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xdl xdl,
    mul_nonneg xdl xh1,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _side,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xdu xs4_17,
    mul_nonneg xvl _r.p_s1,
    _r.p_N,
    _r.p_Nl,
    _p.p_sa,
    _p.p_ar,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _side,
    mul_nonneg _r.p_s1 xs4_17,
    mul_nonneg _r.p_ml xs4_17,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_Nl _r.p_zless,
    mul_nonneg _side xs4_17,
    mul_nonneg _r.p_tu xh1,
    mul_nonneg _p.p_sa _g.p_s2,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xh1 xh1,
    _r.high,
    _r.lowF,
    _r.failed,
    _n.reduced,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    billd,
    valy4,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay03x65
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/2 ≤ h-d) (_vu : h-d ≤ 2/3)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xvl := sub_nonneg.mpr _vl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv1 := line1 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs1_3 : 0 ≤ s-(d+(((h-d))+(1/2))/2) := by
    linarith only [hs,valv1,valw3]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xvl,
    mul_nonneg xvl _g.p_s2,
    mul_nonneg xvl xh1,
    _r.p_s1,
    _ee,
    mul_nonneg _r.p_s0 _r.p_s1,
    mul_nonneg _r.p_s0 _ee,
    mul_nonneg _r.p_s1 _r.p_e,
    mul_nonneg _r.p_s1 _r.p_zless,
    mul_nonneg _p.p_sa xh1,
    mul_nonneg _p.p_sa xs1_3,
    mul_nonneg _ee _g.p_s2,
    _r.high,
    _r.lowF,
    valy6,
    hz]

end Frankl.NearQuarter
