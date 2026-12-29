module

public import Frankl.FourthLines

/-!
# Low maximum and third interval, part 3
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell03x13
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 7/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xvl := sub_nonneg.mpr _vl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv4 := line4 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs4_17 : 0 ≤ s-(d+((1-(h-d))+(5/4-(h+d)))/2) := by
    linarith only [hs,valv4,valw17]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xhl _r.p_s1,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _p.p_sa,
    _r.p_N,
    _p.p_az,
    _p.p_ar,
    mul_nonneg _r.p_d2 _p.p_sa,
    mul_nonneg _r.p_s0 _p.p_ar,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs4_17,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg _p.p_az xh1,
    mul_nonneg _p.p_ar xh21,
    mul_nonneg xh1 xh1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell03x14
    (_r : Data h d d s m l N t u W H J)
    (_p : Last h d d s m t a H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 0 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/2 ≤ h-d) (_vu : h-d ≤ 2/3)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xvl := sub_nonneg.mpr _vl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy6 := line6 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xvl,
    mul_nonneg xvl _s2,
    mul_nonneg xvl xh1,
    mul_nonneg xwl _r.p_s1,
    _r.p_s1,
    mul_nonneg _r.p_hmin _r.p_s1,
    mul_nonneg _r.p_s1 _s2,
    mul_nonneg _p.p_sa _p.p_sa,
    _r.high,
    _r.lowF,
    valy6,
    hz]

end Frankl.QuarterFC
