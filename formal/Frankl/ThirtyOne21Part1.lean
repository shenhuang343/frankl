module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and first interval, part 1
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay21x1
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 17/48)
    (_dl : 5/16 ≤ d) (_du : d ≤ 1/3)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 2/3) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv64 := line64 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw1 := line1 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs64_1 : 0 ≤ s-(d+((5*(h-d))+((h+d)))/2) := by
    linarith only [hs,valv64,valw1]
  have valh30 := line30 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh30 := sub_nonneg.mpr valh30
  have billc := _c.outer
  unfold firstScale at billc
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy1 := line1 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [mul_nonneg xdl _r.p_tu,
    mul_nonneg xdl _r.p_tv,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xwl xd1,
    mul_nonneg xwl _r.p_s0,
    mul_nonneg xwl _r.p_Nu,
    _r.p_ml,
    _r.p_m,
    _r.p_N,
    xs64_1,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 xh30,
    mul_nonneg xd1 xs64_1,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs64_1,
    mul_nonneg _r.p_ml xs64_1,
    mul_nonneg _r.p_N xs64_1,
    mul_nonneg _r.p_tl _p.p_sb,
    mul_nonneg _r.p_tl xh30,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs64_1,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg xs64_1 xs64_1,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    billc,
    valy1,
    hz]

set_option maxHeartbeats 5000000 in
lemma pay21x2
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_15 : 0 ≤ s-(d+((4*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv25,valw15]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  obtain ⟨z,hy,hz⟩ := _r.derivative
  have valy21 := line21 hy (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  linarith only [xhu,
    mul_nonneg xhu _r.p_s1,
    mul_nonneg xwu _r.p_d3,
    mul_nonneg xwu _r.p_Nl,
    _r.p_m,
    _r.p_N,
    _ee,
    xs25_15,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs25_15,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_15,
    mul_nonneg _r.p_l _r.p_zless,
    mul_nonneg _r.p_N xs25_15,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_sa xh4,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    _r.high,
    reflect,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.lowF,
    valy21,
    hz,
    _r.lowJ]

set_option maxHeartbeats 5000000 in
lemma pay21x3
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/3 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xvu := sub_nonneg.mpr _vu
  have valh4 := line4 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh4 := sub_nonneg.mpr valh4
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_15 : 0 ≤ s-(d+((4*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv25,valw15]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have billc := _c.outer
  unfold firstScale at billc
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xhu _r.p_s0,
    mul_nonneg xvu _r.p_tu,
    mul_nonneg xvu xh4,
    mul_nonneg xwu xwu,
    mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu _side,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs25_15,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 xs25_15,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_m,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs25_15,
    mul_nonneg _r.p_ml xs25_15,
    mul_nonneg _r.p_N xs25_15,
    mul_nonneg _side xh4,
    mul_nonneg _r.p_tu xs25_15,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs25_15,
    mul_nonneg xs25_15 xs25_15,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay21x4
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 5/48)
    (_wl : 11/16 ≤ h+d) (_wu : h+d ≤ 3/4) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_15 : 0 ≤ s-(d+((3*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv2,valw15]
  have billc := _c.outer
  unfold firstScale at billc
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [xhl,
    mul_nonneg xhl xd1,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xdl _r.p_tu,
    mul_nonneg xdu _r.p_tl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvu xh9,
    mul_nonneg xwu _r.p_Nl,
    _r.p_l,
    _r.p_m,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs2_15,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg _r.p_d3 _r.p_m,
    mul_nonneg _r.p_d3 _p.p_sb,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xs2_15,
    mul_nonneg _r.p_ml xh9,
    mul_nonneg _r.p_ml xs2_15,
    mul_nonneg _r.p_N xh9,
    mul_nonneg _r.p_N xs2_15,
    mul_nonneg _r.p_tl xh9,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs2_15,
    mul_nonneg xh9 xs2_15,
    mul_nonneg xs2_15 xs2_15,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay21x5
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have valh9 := line9 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh9 := sub_nonneg.mpr valh9
  have xwl := sub_nonneg.mpr _wl
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_3 : 0 ≤ s-(d+((4*(h-d))+(1/2))/2) := by
    linarith only [hs,valv25,valw3]
  have billc := _c.outer
  unfold firstScale at billc
  have reflect := _r.lowP (1-h-d) (by rw [max_eq_right (by linarith only [_hu])])
  linarith only [mul_nonneg xvl xvu,
    mul_nonneg xvl _r.p_Nl,
    mul_nonneg xvl _r.p_tl,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvu xh9,
    xwl,
    mul_nonneg xwl xd1,
    mul_nonneg xwl _r.p_s1,
    mul_nonneg xwl _r.p_Nu,
    mul_nonneg xwl _r.p_tu,
    mul_nonneg xwl _r.p_tv,
    _r.p_m,
    _r.p_N,
    _ee,
    _p.p_sb,
    xs25_3,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg _r.p_s0 _r.p_ml,
    mul_nonneg _r.p_s1 _r.p_l,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 xh9,
    mul_nonneg _r.p_ml _r.p_zless,
    mul_nonneg _r.p_N xs25_3,
    mul_nonneg _r.p_tl xh9,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _r.p_tv xs25_3,
    mul_nonneg _ee _r.p_zless,
    mul_nonneg xh9 xs25_3,
    _r.failed,
    billc,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    reflect]

set_option maxHeartbeats 5000000 in
lemma pay21x6
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  have xhl := sub_nonneg.mpr _hl
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv25 := line25 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw3 := line3 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs25_3 : 0 ≤ s-(d+((4*(h-d))+(1/2))/2) := by
    linarith only [hs,valv25,valw3]
  linarith only [xhl,
    _ee,
    _p.p_sb,
    xs25_3]

end Frankl.NearQuarter
