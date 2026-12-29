module

public import Frankl.FourthLines

/-!
# Low maximum and second interval, part 5
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell02x25
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 5/24)
    (_vl : 5/12 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 7/8) : False := by
  have xvl := sub_nonneg.mpr _vl
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv52 := line52 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs52_10 : 0 ≤ s-(d+((3/2-2*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv52,valw10]
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy4 := line4 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xvl xh1,
    _r.p_s1,
    xs52_10,
    mul_nonneg _r.p_d2 xh1,
    mul_nonneg _r.p_d3 xs52_10,
    mul_nonneg _r.p_s1 xs52_10,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh1,
    mul_nonneg xh1 xs52_10,
    _r.high,
    valy4,
    hz]

set_option maxHeartbeats 4000000 in
lemma cell02x26
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
    (_s2 : 0 ≤ s-2*d)
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 3/8 ≤ h-d) (_vu : h-d ≤ 11/24)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 11/12) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv19 := line19 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs19_10 : 0 ≤ s-(d+((5/8)+(3-3*(h+d)))/2) := by
    linarith only [hs,valv19,valw10]
  have valw17 := line17 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs19_17 : 0 ≤ s-(d+((5/8)+(5/4-(h+d)))/2) := by
    linarith only [hs,valv19,valw17]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  linarith only [mul_nonneg xvl xvl,
    mul_nonneg xwl _p.p_ar,
    _r.p_s1,
    _r.p_N,
    _p.p_az,
    xs19_10,
    xs19_17,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs19_10,
    mul_nonneg _r.p_ml _s2,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _p.p_sa _p.p_sa,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa _p.p_ab,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_az xh1,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_ar xs19_10,
    mul_nonneg _p.p_sb xs19_10,
    mul_nonneg xh1 xs19_10,
    mul_nonneg xh1 xs19_17,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF]

set_option maxHeartbeats 4000000 in
lemma cell02x27
    (_r : Data h d d s m l N t u W H J)
    (_p : Next h d d s m t a b H)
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
    _p.p_sb,
    mul_nonneg _r.p_hmin _r.p_s1,
    mul_nonneg _p.p_sb _p.p_sb,
    mul_nonneg _p.p_sb xh1,
    _r.high,
    valy6,
    hz]

end Frankl.QuarterFC
