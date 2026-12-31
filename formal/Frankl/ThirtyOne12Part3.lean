module

public import Frankl.ThirtyOneLines

/-!
# Intermediate maximum and second interval, part 3
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay12x13
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 15/32 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 13/16) : False := by
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_3 : 0 ≤ s-(d+((1/2)+(1/2))/2) := by
    linarith only [hs,valv3,valw3]
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xvu _r.p_N,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu xs3_3,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_Nu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _p.p_sa,
    _r.p_l,
    _r.p_N,
    _r.p_Nl,
    _p.p_ar,
    xs3_3,
    mul_nonneg xd1 xd1,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s0 xs3_3,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_3,
    mul_nonneg _r.p_ml xs3_3,
    mul_nonneg _r.p_l _r.p_zless,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs3_3,
    mul_nonneg _r.p_tu _p.p_sa,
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
lemma pay12x14
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 43/48) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xhu := sub_nonneg.mpr _hu
  have xwu := sub_nonneg.mpr _wu
  have xdu := sub_nonneg.mpr _du
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_17 : 0 ≤ s-(d+((2*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv6,valw17]
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs3_17 : 0 ≤ s-(d+((1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv3,valw17]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhl xhu,
    mul_nonneg xhl xwu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl xs6_17,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu xs3_17,
    _r.p_N,
    _p.p_ar,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs6_17,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_17,
    mul_nonneg _r.p_ml xs3_17,
    mul_nonneg _r.p_ml xs6_17,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_N xs6_17,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs3_17,
    mul_nonneg _r.p_tl xs6_17,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xs6_17,
    mul_nonneg _ee xs6_17,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg _p.p_sb xs3_17,
    _r.failed,
    _p.regular,
    _r.raised,
    reflect,
    mul_nonneg _ee _r.p_um,
    billd,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay12x15
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 13/48 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_10 : 0 ≤ s-(d+((2*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv6,valw10]
  have valv28 := line28 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs28_10 : 0 ≤ s-(d+(((h-d)+5/16)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv28,valw10]
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs28_45 : 0 ≤ s-(d+(((h-d)+5/16)+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv28,valw45]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have billd := _c.inner
  unfold nextScale at billd
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xdu xdu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tv,
    _r.p_N,
    _r.p_Nl,
    _r.p_um,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs6_10,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_zless,
    mul_nonneg _r.p_s1 xs28_10,
    mul_nonneg _r.p_ml xs28_45,
    mul_nonneg _r.p_N _p.p_sa,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xs28_45,
    mul_nonneg _r.p_tu xs6_10,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs6_10,
    mul_nonneg _r.p_uv _p.p_sa,
    mul_nonneg _r.p_uv _ee,
    mul_nonneg _r.p_uv _r.p_zless,
    mul_nonneg _r.p_um _r.p_zless,
    mul_nonneg xs6_10 xs6_10,
    _r.floor,
    _r.failed,
    billd,
    _r.raised,
    reflect,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay12x16
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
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
