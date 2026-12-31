module

public import Frankl.ThirtyOneLines

/-!
# Intermediate maximum and second interval, part 2
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay12x7
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 17/48 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 7/24)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs7_1 : 0 ≤ s-(d+(((h-d)+1/4)+((h+d)))/2) := by
    linarith only [hs,valv7,valw1]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhu _p.p_sb,
    mul_nonneg xvu xvu,
    mul_nonneg xvu xd1,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_tv,
    xwl,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _p.p_sa,
    xd1,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _p.p_ar,
    xs7_1,
    mul_nonneg xd1 _r.p_s1,
    mul_nonneg xd1 _r.p_Nl,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs7_1,
    mul_nonneg _r.p_ml xs7_1,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_N xs7_1,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs7_1,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs7_1 xs7_1,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay12x8
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv38 := line38 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs38_21 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv38,valw21]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhl xhl,
    mul_nonneg xhu _p.p_sb,
    mul_nonneg xvu xvu,
    mul_nonneg xvu xd1,
    mul_nonneg xwl _p.p_sa,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    xs38_21,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs38_21,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs38_21,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs38_21,
    mul_nonneg _r.p_N xs38_21,
    mul_nonneg _r.p_Nl xs38_21,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _side,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs38_21 xs38_21,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay12x9
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/16 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xhu := sub_nonneg.mpr _hu
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv38 := line38 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw21 := line21 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs38_21 : 0 ≤ s-(d+((2*(h-d)+1/8)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv38,valw21]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl xd1,
    mul_nonneg xhl _p.p_sa,
    mul_nonneg xhu _p.p_sb,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _side,
    mul_nonneg xvl _side,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xwl xwl,
    mul_nonneg xwl xd1,
    mul_nonneg xwl _p.p_sa,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    _r.p_l,
    _r.p_N,
    xs38_21,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs38_21,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs38_21,
    mul_nonneg _r.p_ml _g.p_s2,
    mul_nonneg _r.p_m _p.p_sb,
    mul_nonneg _r.p_R xs38_21,
    mul_nonneg _r.p_N xs38_21,
    mul_nonneg _r.p_Nl xs38_21,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xs38_21,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs38_21 xs38_21,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay12x10
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 15/32)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_15 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv26,valw15]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl xd1,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_m,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvu _r.p_tv,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _p.p_sb,
    _r.p_l,
    _r.p_N,
    xs26_15,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs26_15,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_ml xs26_15,
    mul_nonneg _r.p_Nl xs26_15,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs26_15,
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
lemma pay12x11
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/4 ≤ d) (_du : d ≤ 9/32)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xvu := sub_nonneg.mpr _vu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xvu xd1,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xwu _r.p_ml,
    mul_nonneg xwu _r.p_m,
    mul_nonneg xwu _r.p_tl,
    _r.p_N,
    _r.p_Nl,
    _p.p_ar,
    xs3_15,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _p.p_sa,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs3_15,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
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
    mul_nonneg _r.p_tu _p.p_sa,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay12x12
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 9/32 ≤ d) (_du : d ≤ 5/16)
    (_vl : 1/8 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 13/16) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv26 := line26 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs26_3 : 0 ≤ s-(d+((2*(h-d)+1/8)+(1/2))/2) := by
    linarith only [hs,valv26,valw3]
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_m,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xvu xs26_3,
    mul_nonneg xwl xd1,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl _p.p_sa,
    _r.p_l,
    _r.p_N,
    _r.p_um,
    xs26_3,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs26_3,
    mul_nonneg _r.p_ml xs26_3,
    mul_nonneg _r.p_l _r.p_zless,
    mul_nonneg _r.p_N xs26_3,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs26_3,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs26_3 xs26_3,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect,
    billd]

end Frankl.NearQuarter
