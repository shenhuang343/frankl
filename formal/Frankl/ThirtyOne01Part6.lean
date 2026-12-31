module

public import Frankl.ThirtyOneLines

/-!
# Low maximum and first interval, part 6
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay01x31
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 3/16 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_21 : 0 ≤ s-(d+(((h-d)+1/4)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv7,valw21]
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold firstScale at billd
  linarith only [xdu,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_zless,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xwu _p.p_bz,
    _r.p_l,
    _r.p_N,
    xs7_21,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_d3 xs7_21,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 xs7_21,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 _p.p_bz,
    mul_nonneg _r.p_s1 xs7_21,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_l _ee,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_Nu _p.p_sb,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _ee,
    mul_nonneg _ee _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xh4,
    mul_nonneg _p.p_br xs7_21,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay01x32
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 0 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold firstScale at billd
  linarith only [xvl,
    mul_nonneg xvl _r.p_d2,
    mul_nonneg xvl _r.p_d3,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_Nu,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu xh4,
    _r.p_N,
    _r.p_Nl,
    _ee,
    _p.p_sb,
    xs3_3,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_d3 xs3_3,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_ml xs3_3,
    mul_nonneg _r.p_N _g.p_s2,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay01x33
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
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
lemma pay01x34
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  have billd := _c.inner
  unfold firstScale at billd
  linarith only [mul_nonneg xhl xh102,
    mul_nonneg xdl _ee,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl xh102,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xwl _ee,
    _r.p_N,
    _r.p_Nl,
    xs3_3,
    xs3_15,
    mul_nonneg _r.p_d2 _p.p_sb,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_15,
    mul_nonneg _r.p_ml xs3_3,
    mul_nonneg _r.p_R xs3_15,
    mul_nonneg _r.p_N _g.p_s2,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_Nl _ee,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb _r.p_zless,
    mul_nonneg _g.p_s2 xs3_3,
    mul_nonneg xh102 xs3_15,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay01x35
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/12 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_17 : 0 ≤ s-(d+((1-(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv4,valw17]
  linarith only [xdu,
    _r.p_s1,
    _ee,
    _p.p_sb,
    xs4_17]

set_option maxHeartbeats 5000000 in
lemma pay01x36
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ d-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/2 ≤ h-d) (_vu : h-d ≤ 2/3)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv1 := line1 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs1_3 : 0 ≤ s-(d+(((h-d))+(1/2))/2) := by
    linarith only [hs,valv1,valw3]
  linarith only [xdu,
    xvl,
    _ee,
    _p.p_sb,
    xs1_3]

end Frankl.NearQuarter
