module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and second interval, part 8
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay22x43
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 47/48 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvl := sub_nonneg.mpr _vl
  have valh265 := line265 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh265 := sub_nonneg.mpr valh265
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw255 := line255 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_255 : 0 ≤ s-(d+((3*(h-d)-1/4)+(6-6*(h+d)))/2) := by
    linarith only [hs,valv11,valw255]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy32 := line32 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_ul,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _p.p_sa,
    _side,
    xh265,
    xs11_255,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs11_255,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _side,
    mul_nonneg _r.p_s1 xs11_255,
    mul_nonneg _r.p_m xh265,
    mul_nonneg _r.p_Nl xh265,
    mul_nonneg _r.p_tl xh265,
    mul_nonneg _r.p_tv xs11_255,
    mul_nonneg _r.p_ul xh265,
    mul_nonneg _r.p_um xs11_255,
    mul_nonneg _p.p_sb xs11_255,
    mul_nonneg _r.p_zless xh265,
    mul_nonneg xh265 xs11_255,
    _r.high,
    valy32,
    hz,
    reflect,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay22x44
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 47/48 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh265 := line265 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh265 := sub_nonneg.mpr valh265
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw255 := line255 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_255 : 0 ≤ s-(d+((3*(h-d)-1/4)+(6-6*(h+d)))/2) := by
    linarith only [hs,valv11,valw255]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billh := _o.inner
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [xhl,
    mul_nonneg xhl xh265,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _r.p_ul,
    mul_nonneg xvl _r.p_zbase,
    mul_nonneg xvl xh265,
    mul_nonneg xwl _r.p_N,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu xs11_255,
    _r.p_Nl,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg _r.p_d2 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs11_255,
    mul_nonneg _r.p_N _r.p_zless,
    mul_nonneg _r.p_Nl xh265,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_ul xh265,
    mul_nonneg _r.p_zbase xh265,
    mul_nonneg xh265 xs11_255,
    _r.failed,
    billh,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.useTwo _side,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay22x45
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 7/24 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_122 : 0 ≤ s-(d+((2*(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv6,valw122]
  have xwu := sub_nonneg.mpr _wu
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have valv19 := line19 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs19_122 : 0 ≤ s-(d+((5/8)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv19,valw122]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [mul_nonneg xvl xvl,
    mul_nonneg xvu _r.p_um,
    mul_nonneg xvu xs6_122,
    mul_nonneg xwu _r.p_ul,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xh1,
    xs19_122,
    mul_nonneg xd1 _r.p_s1,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs6_122,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_m xh1,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _r.p_tl xh1,
    mul_nonneg _r.p_tv xs6_122,
    mul_nonneg _r.p_um xh1,
    mul_nonneg _r.p_zless xh1,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay22x46
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 7/24 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv19 := line19 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs19_122 : 0 ≤ s-(d+((5/8)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv19,valw122]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs6_122 : 0 ≤ s-(d+((2*(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv6,valw122]
  have billh := _o.inner
  linarith only [mul_nonneg xvl _r.p_d2,
    mul_nonneg xvl _r.p_s0,
    mul_nonneg xvl _r.p_uv,
    mul_nonneg xvl _r.p_zless,
    mul_nonneg xvu _r.p_s1,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl xh1,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu _side,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu xs19_122,
    _r.p_N,
    _r.p_Nl,
    xs19_122,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 xs6_122,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _side xh1,
    mul_nonneg _r.p_tv _r.p_zless,
    mul_nonneg _r.p_um xs19_122,
    _r.floor,
    _r.bonusFloor _side,
    _r.failed,
    billh,
    _g.useTwo _side,
    _r.lowN]

end Frankl.NearQuarter
