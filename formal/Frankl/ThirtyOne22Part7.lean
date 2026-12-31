module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and second interval, part 7
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay22x37
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 29/48 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 35/96)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 47/48) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv79 := line79 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw107 := line107 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_107 : 0 ≤ s-(d+((4*(h-d)-1/2)+(49/16-3*(h+d)))/2) := by
    linarith only [hs,valv79,valw107]
  have valh389 := line389 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh389 := sub_nonneg.mpr valh389
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_122 : 0 ≤ s-(d+((4*(h-d)-1/2)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv79,valw122]
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xdl _r.p_tv,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl _r.p_um,
    mul_nonneg xvl _side,
    mul_nonneg xvl _r.p_ul,
    mul_nonneg xwl xwu,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl xs79_107,
    mul_nonneg xwu _r.p_l,
    mul_nonneg xwu xh389,
    _r.p_N,
    _r.p_Nl,
    mul_nonneg xd1 xs79_107,
    mul_nonneg _r.p_d3 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs79_122,
    mul_nonneg _r.p_N xs79_107,
    mul_nonneg _r.p_Nl xs79_107,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs79_122,
    mul_nonneg _r.p_ul xs79_107,
    mul_nonneg _r.p_um _ee,
    _r.gain _side,
    billd,
    _r.raised,
    _r.lowN,
    _r.failed,
    mul_nonneg _ee _r.p_um,
    _g.useTwo _side]

set_option maxHeartbeats 5000000 in
lemma pay22x38
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 59/96 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 47/48 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv79 := line79 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw255 := line255 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_255 : 0 ≤ s-(d+((4*(h-d)-1/2)+(6-6*(h+d)))/2) := by
    linarith only [hs,valv79,valw255]
  have xwu := sub_nonneg.mpr _wu
  have valh326 := line326 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh326 := sub_nonneg.mpr valh326
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy32 := line32 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvu xs79_255,
    xwu,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu _r.p_zless,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _p.p_sa,
    _side,
    xh326,
    xs79_255,
    mul_nonneg xd1 _side,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 _p.p_sa,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _side,
    mul_nonneg _r.p_s1 xs79_255,
    mul_nonneg _r.p_tv xs79_255,
    mul_nonneg _r.p_ul xh326,
    mul_nonneg _r.p_um xs79_255,
    mul_nonneg _p.p_sa xh326,
    mul_nonneg _p.p_sb xs79_255,
    mul_nonneg _side _r.p_zless,
    mul_nonneg _r.p_zless xh326,
    mul_nonneg xs79_255 xs79_255,
    _r.high,
    valy32,
    hz,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay22x39
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 59/96 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 47/48 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwl := sub_nonneg.mpr _wl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have valh326 := line326 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh326 := sub_nonneg.mpr valh326
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv79 := line79 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw255 := line255 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_255 : 0 ≤ s-(d+((4*(h-d)-1/2)+(6-6*(h+d)))/2) := by
    linarith only [hs,valv79,valw255]
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billh := _o.inner
  have billd := _c.inner
  unfold nextScale at billd
  linarith only [mul_nonneg xhu xwl,
    mul_nonneg xhu _r.p_s1,
    mul_nonneg xhu _r.p_l,
    mul_nonneg xdu _r.p_ul,
    mul_nonneg xvl xh326,
    mul_nonneg xvl xs79_255,
    mul_nonneg xwl _r.p_N,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl xs79_255,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _r.p_ul,
    _r.p_Nl,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg _r.p_d2 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 xs79_255,
    mul_nonneg _r.p_N xs79_255,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs79_255,
    mul_nonneg _r.p_ul xh326,
    mul_nonneg _r.p_zbase xh326,
    mul_nonneg _r.p_zbase xs79_255,
    mul_nonneg xh326 xh326,
    _r.failed,
    billh,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.useTwo _side,
    billd]

set_option maxHeartbeats 5000000 in
lemma pay22x40
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 5/16 ≤ d) (_du : d ≤ 1/3)
    (_vl : 7/24 ≤ h-d) (_vu : h-d ≤ 17/48)
    (_wl : 15/16 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv19 := line19 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs19_53 : 0 ≤ s-(d+((5/8)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv19,valw53]
  have valv50 := line50 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs50_53 : 0 ≤ s-(d+(((h-d)+5/16)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv50,valw53]
  linarith only [xdu,
    _r.p_s1,
    xs19_53,
    xs50_53]

set_option maxHeartbeats 5000000 in
lemma pay22x41
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 13/48 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  have valh265 := line265 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh265 := sub_nonneg.mpr valh265
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_122 : 0 ≤ s-(d+((3*(h-d)-1/4)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv11,valw122]
  have valv74 := line74 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs74_122 : 0 ≤ s-(d+((2*(h-d)+1/32)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv74,valw122]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv28 := line28 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs28_122 : 0 ≤ s-(d+(((h-d)+5/16)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv28,valw122]
  linarith only [mul_nonneg xdu _r.p_ul,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _side,
    xh265,
    xs11_122,
    xs74_122,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs11_122,
    mul_nonneg _r.p_d2 xh265,
    mul_nonneg _r.p_s0 xh265,
    mul_nonneg _r.p_s1 _r.p_s1,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs11_122,
    mul_nonneg _r.p_Nl xh265,
    mul_nonneg _r.p_zless xs28_122,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay22x42
    (_r : Sheet h d e s m l N t u W H J)
    (_p : Next h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/2))
    (_c : Remainder h d s m t H (nextScale d e s))
    (_o : Remainder h d s m t H ((s-d)/3))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 13/48 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh265 := line265 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh265 := sub_nonneg.mpr valh265
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv28 := line28 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs28_122 : 0 ≤ s-(d+(((h-d)+5/16)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv28,valw122]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs11_122 : 0 ≤ s-(d+((3*(h-d)-1/4)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv11,valw122]
  have billh := _o.inner
  linarith only [mul_nonneg xhl _r.p_uv,
    mul_nonneg xhl _r.p_um,
    mul_nonneg xhl xh265,
    mul_nonneg xdu _r.p_ul,
    mul_nonneg xvu _r.p_s1,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl xh265,
    _r.p_N,
    _r.p_Nl,
    xs28_122,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg xd1 xs11_122,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_tv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 xs11_122,
    mul_nonneg _r.p_ml xs11_122,
    mul_nonneg _r.p_Nl xh265,
    mul_nonneg _r.p_tu xs11_122,
    mul_nonneg _r.p_tv _r.p_zless,
    mul_nonneg _r.p_ul xs11_122,
    mul_nonneg _r.p_zless xs28_122,
    _r.floor,
    _r.bonusFloor _side,
    _r.failed,
    billh,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowN,
    _g.useTwo _side]

end Frankl.NearQuarter
