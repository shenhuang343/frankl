module

public import Frankl.ThirtyOneLines

/-!
# Intermediate maximum and first interval, part 2
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay11x7
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 11/16) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xdu := sub_nonneg.mpr _du
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw40 := line40 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_40 : 0 ≤ s-(d+((3*(h-d))+(5/8))/2) := by
    linarith only [hs,valv2,valw40]
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_21 : 0 ≤ s-(d+((3*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv2,valw21]
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billc := _c.outer
  unfold firstScale at billc
  have billd := _c.inner
  unfold firstScale at billd
  linarith only [mul_nonneg xhl xd1,
    mul_nonneg xdu _side,
    mul_nonneg xdu _p.p_sb,
    mul_nonneg xwu _p.p_sb,
    mul_nonneg xwu xs2_40,
    _r.p_l,
    _r.p_N,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs2_21,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _r.p_e,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_m xs2_40,
    mul_nonneg _r.p_N xs2_40,
    mul_nonneg _r.p_Nl xs2_40,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xh4,
    mul_nonneg _side xs2_40,
    mul_nonneg _r.p_tu xs2_21,
    mul_nonneg _r.p_tv xs2_21,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee xh4,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs2_40,
    mul_nonneg _g.p_s2 xs2_40,
    mul_nonneg xs2_21 xs2_21,
    mul_nonneg xs2_40 xs2_40,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billc,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay11x8
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv38 := line38 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs38_21 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv38,valw21]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhl _r.p_Nu,
    mul_nonneg xhl _r.p_tl,
    mul_nonneg xhl _g.p_s2,
    mul_nonneg xhl _r.p_zless,
    mul_nonneg xwu _r.p_ml,
    _r.p_l,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs38_21,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_d3 xs38_21,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs38_21,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_N xs38_21,
    mul_nonneg _r.p_Nl xs38_21,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs38_21,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs38_21 xs38_21,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay11x9
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 13/16) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_15 : 0 ≤ s-(d+(((h-d)+1/4)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv7,valw15]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_3 : 0 ≤ s-(d+(((h-d)+1/4)+(1/2))/2) := by
    linarith only [hs,valv7,valw3]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold firstScale at billd
  linarith only [mul_nonneg xhu xh52,
    mul_nonneg xvu xs7_15,
    _r.p_N,
    _r.p_Nl,
    _ee,
    _p.p_sb,
    xs7_15,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs7_15,
    mul_nonneg _r.p_ml xs7_3,
    mul_nonneg _r.p_ml xs7_15,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs7_3,
    mul_nonneg _r.p_tl xs7_15,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _g.p_s2 xs7_3,
    mul_nonneg xh52 xs7_3,
    mul_nonneg xs7_3 xs7_15,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay11x10
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 43/48) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_17 : 0 ≤ s-(d+((2*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv6,valw17]
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs7_17 : 0 ≤ s-(d+(((h-d)+1/4)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv7,valw17]
  have xd0 : 0 ≤ (1/2-d) := by linarith only [_dl,_du]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs3_17 : 0 ≤ s-(d+((1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv3,valw17]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  have billd := _c.inner
  unfold firstScale at billd
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tv,
    _r.p_N,
    _r.p_Nl,
    _ee,
    _p.p_sb,
    xs6_17,
    xs7_17,
    mul_nonneg xd0 _p.p_sb,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d2 _p.p_sb,
    mul_nonneg _r.p_d3 xs3_17,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_ml xs3_17,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs3_17,
    mul_nonneg _r.p_tl xs6_17,
    mul_nonneg _r.p_ul _p.p_sb,
    mul_nonneg _r.p_ul xs3_17,
    mul_nonneg _r.p_ul xs6_17,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_zless xs6_17,
    _r.failed,
    _p.regular,
    _r.raised,
    reflect,
    mul_nonneg _ee _r.p_um,
    billd,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay11x11
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 13/48 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_45 : 0 ≤ s-(d+((2*(h-d))+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv6,valw45]
  linarith only [_ee,
    _p.p_sb,
    xs6_45]

set_option maxHeartbeats 5000000 in
lemma pay11x12
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 47/48) : False := by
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

end Frankl.NearQuarter
