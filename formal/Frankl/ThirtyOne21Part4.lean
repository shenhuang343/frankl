module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and first interval, part 4
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay21x19
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_122 : 0 ≤ s-(d+((2*(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv6,valw122]
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xdu _r.p_ul,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _p.p_sa,
    mul_nonneg xvu xs6_122,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _r.p_um,
    _ee,
    _side,
    xs6_122,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs6_122,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs6_122,
    mul_nonneg _r.p_Nl xh1,
    mul_nonneg _p.p_sa xh1,
    mul_nonneg _r.p_zless xh1,
    _r.high,
    reflect,
    _r.lowJ,
    _r.floor]

set_option maxHeartbeats 5000000 in
lemma pay21x20
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/3 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_122 : 0 ≤ s-(d+((2*(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv6,valw122]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billd := _c.inner
  unfold firstScale at billd
  linarith only [mul_nonneg xhl xh1,
    mul_nonneg xvl xvl,
    mul_nonneg xvl _side,
    mul_nonneg xvl _r.p_ul,
    mul_nonneg xvl _r.p_zbase,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwl xh1,
    mul_nonneg xwu xs6_122,
    _r.p_N,
    _r.p_Nl,
    _ee,
    _p.p_sb,
    xs6_122,
    mul_nonneg xd1 _r.p_tv,
    mul_nonneg _r.p_d2 _r.p_Nl,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_l xh1,
    mul_nonneg _r.p_z _p.p_sb,
    mul_nonneg _r.p_Nl _p.p_sa,
    mul_nonneg _r.p_Nl _r.p_e,
    mul_nonneg _side _p.p_sb,
    mul_nonneg _side xh1,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv xs6_122,
    mul_nonneg _r.p_ul xh1,
    mul_nonneg _r.p_uv xs6_122,
    mul_nonneg _r.p_um _ee,
    mul_nonneg _r.p_um _p.p_sb,
    mul_nonneg _r.p_um xs6_122,
    _r.failed,
    billd,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    _g.useTwo _side]

end Frankl.NearQuarter
