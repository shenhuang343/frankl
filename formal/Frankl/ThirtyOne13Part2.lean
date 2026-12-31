module

public import Frankl.ThirtyOneLines

/-!
# Intermediate maximum and third interval, part 2
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay13x7
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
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
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs3_17 : 0 ≤ s-(d+((1/2)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv3,valw17]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs6_17 : 0 ≤ s-(d+((2*(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv6,valw17]
  have valv7 := line7 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs7_17 : 0 ≤ s-(d+(((h-d)+1/4)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv7,valw17]
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have billd := _c.inner
  linarith only [mul_nonneg xhl xhu,
    mul_nonneg xhl xwu,
    mul_nonneg xdu xvl,
    mul_nonneg xdu _p.p_az,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwu xs3_17,
    _r.p_N,
    _r.p_Nl,
    _p.p_ar,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs6_17,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_17,
    mul_nonneg _r.p_ml xs6_17,
    mul_nonneg _r.p_ml xs7_17,
    mul_nonneg _r.p_N _r.p_zless,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_tl xs3_17,
    mul_nonneg _r.p_tl xs6_17,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs6_17 xs6_17,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay13x8
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
    (_g : SmallHead h d e s m t W H)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 1/4 ≤ d) (_du : d ≤ 5/16)
    (_vl : 13/48 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_10 : 0 ≤ s-(d+((2*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv6,valw10]
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv28 := line28 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs28_10 : 0 ≤ s-(d+(((h-d)+5/16)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv28,valw10]
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs28_45 : 0 ≤ s-(d+(((h-d)+5/16)+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv28,valw45]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have billd := _c.inner
  linarith only [mul_nonneg xdu _r.p_tl,
    mul_nonneg xdu _g.p_s2,
    mul_nonneg xvu xs6_10,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_tv,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _p.p_ar,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xs6_10,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 xs28_10,
    mul_nonneg _r.p_ml xs28_45,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _r.p_tl xs28_45,
    mul_nonneg _r.p_tu xs6_10,
    mul_nonneg _r.p_tv xs6_10,
    mul_nonneg _p.p_ar _g.p_s2,
    mul_nonneg xs6_10 xs6_10,
    _r.floor,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _n.reduced]

set_option maxHeartbeats 5000000 in
lemma pay13x9
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Last h d e s (m-1/64) t a H)
    (_n : Numbers d s t a H ((s-d)/3))
    (_c : Remainder h d s m t H ((s-d)/7))
    (_o : d ≤ 1/8 → Numbers d s t a H d)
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
