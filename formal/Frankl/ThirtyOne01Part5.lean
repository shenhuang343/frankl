module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and first interval, part 5
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay01x25
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 17/32) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have mid := hc (by linarith only [_wl]) (by linarith only [_wu])
  rw [min_eq_left (by linarith only [_du] : (5:ℝ)/8 ≤ 3/2-4*d)] at mid
  have xb7 : 0 ≤ s-d-(((h-d)+1/4)+(5/8))/2 := by
    linarith only [hs,valv7,mid]
  linarith only [xdu,
    xvl,
    _ee,
    _p.p_sb,
    xb7]

set_option maxHeartbeats 5000000 in
lemma pay01x26
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 3/32 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 53/96) : False := by
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_102 : 0 ≤ s-(d+(((h-d)+1/4)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv7,valw102]
  linarith only [xvl,
    _ee,
    _p.p_sb,
    xs7_102]

set_option maxHeartbeats 5000000 in
lemma pay01x27
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 29/96 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 11/96)
    (_wl : 25/48 ≤ h+d) (_wu : h+d ≤ 7/12) : False := by
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw111 := line111 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_111 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)+1/16))/2) := by
    linarith only [hs,valv7,valw111]
  have valv113 := line113 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw102 := line102 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs113_102 : 0 ≤ s-(d+((2*(h-d)+5/32)+(2*(h+d)-1/2))/2) := by
    linarith only [hs,valv113,valw102]
  have valh6 := line6 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh6 := sub_nonneg.mpr valh6
  have xs113_111 : 0 ≤ s-(d+((2*(h-d)+5/32)+((h+d)+1/16))/2) := by
    linarith only [hs,valv113,valw111]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [xvl,
    mul_nonneg xvl _r.p_d2,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs7_111,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _ee,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs7_111,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs113_102,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs7_111,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _ee,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xs113_102,
    mul_nonneg xh6 xs113_111,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    _r.lowR]

set_option maxHeartbeats 5000000 in
lemma pay01x28
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_40 : 0 ≤ s-(d+(((h-d)+1/4)+(5/8))/2) := by
    linarith only [hs,valv7,valw40]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhl xvl,
    mul_nonneg xvu xvu,
    mul_nonneg xvu _r.p_Nl,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs7_40,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_d3 xs7_40,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _ee,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs7_40,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs7_40,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs7_40,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs7_40 xs7_40,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay01x29
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valh19 := line19 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh19 := sub_nonneg.mpr valh19
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_1 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)))/2) := by
    linarith only [hs,valv7,valw1]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [xvl,
    mul_nonneg xvl _r.p_d2,
    mul_nonneg xwu xh19,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs7_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_d3 xs7_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _ee,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs7_1,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs7_1,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs7_1,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs7_1 xs7_1,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay01x30
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/8) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_1 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)))/2) := by
    linarith only [hs,valv7,valw1]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [xhl,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xvl xvl,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs7_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_d3 xs7_1,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _ee,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs7_1,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs7_1,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xs7_1,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs7_1 xs7_1,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect]

end Frankl.NearQuarter
