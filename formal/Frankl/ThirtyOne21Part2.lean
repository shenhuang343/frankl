module

public import Frankl.ThirtyOneLines

/-!
# Large maximum and first interval, part 2
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 5000000 in
lemma pay21x7
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 3/16)
    (_wl : 35/48 ≤ h+d) (_wu : h+d ≤ 5/6) : False := by
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv38 := line38 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs38_15 : 0 ≤ s-(d+((2*(h-d)+1/8)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv38,valw15]
  linarith only [_ee,
    _p.p_sb,
    xs38_15]

set_option maxHeartbeats 5000000 in
lemma pay21x8
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xwu := sub_nonneg.mpr _wu
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [mul_nonneg xwu _r.p_Nl,
    mul_nonneg xwu xh52,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _ee,
    _p.p_sb,
    _side,
    xh52,
    xs2_10,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _p.p_sb,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs2_10,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s0 _r.p_Nl,
    mul_nonneg _r.p_s0 xh52,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _r.p_N xs2_10,
    mul_nonneg _p.p_sa xh52,
    mul_nonneg _p.p_sb _r.p_zless,
    mul_nonneg xs2_10 xs2_10,
    _r.high,
    _r.lowN,
    _r.floor,
    _r.failed,
    _r.capR,
    _r.raised,
    mul_nonneg _ee _r.p_um,
    _r.capZ]

set_option maxHeartbeats 5000000 in
lemma pay21x9
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/3 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xwu := sub_nonneg.mpr _wu
  have valh52 := line52 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh52 := sub_nonneg.mpr valh52
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_tu,
    _r.p_uv,
    _ee,
    _p.p_sb,
    xh52,
    xs2_10,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 xs2_10,
    mul_nonneg _r.p_s0 xh52,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg xs2_10 xs2_10,
    _r.bonusFloor _side]

set_option maxHeartbeats 5000000 in
lemma pay21x10
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [xhl,
    mul_nonneg xhl xh102,
    mul_nonneg xvl xvl,
    mul_nonneg xvu _r.p_um,
    mul_nonneg xwu _r.p_l,
    _r.p_N,
    _r.p_Nl,
    _r.p_uv,
    _ee,
    _p.p_sb,
    _side,
    xs2_10,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _p.p_sb,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs2_10,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _r.p_R xs2_10,
    mul_nonneg _r.p_N xh102,
    mul_nonneg _r.p_Nl xh102,
    mul_nonneg _r.p_uv _r.p_zless,
    mul_nonneg _p.p_sb _r.p_zless,
    mul_nonneg xh102 xs2_10,
    _r.high,
    _r.lowN,
    _r.floor,
    _r.failed,
    _r.capZ,
    _r.raised,
    mul_nonneg _ee _r.p_um]

set_option maxHeartbeats 5000000 in
lemma pay21x11
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ t+1/32)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 1/3 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv2 := line2 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw10 := line10 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs2_10 : 0 ≤ s-(d+((3*(h-d))+(3-3*(h+d)))/2) := by
    linarith only [hs,valv2,valw10]
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  linarith only [xhl,
    mul_nonneg xhl xh102,
    mul_nonneg xvl xvl,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_tu,
    _r.p_uv,
    _ee,
    _p.p_sb,
    xs2_10,
    mul_nonneg xd1 _r.p_N,
    mul_nonneg xd1 _r.p_tu,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _p.p_sb,
    mul_nonneg xd1 xs2_10,
    mul_nonneg _r.p_s1 _p.p_sb,
    mul_nonneg _r.p_s1 xs2_10,
    mul_nonneg _p.p_sb _r.p_zless,
    mul_nonneg xh102 xs2_10,
    _r.high,
    _r.lowN,
    _r.bonusFloor _side]

set_option maxHeartbeats 5000000 in
lemma pay21x12
    (_r : Sheet h d e s m l N t u W H J)
    (_p : First h d e s (m-1/64) t a b H)
    (_n : Numbers d s t a H ((s-d)/1))
    (_c : Remainder h d s m t H (firstScale d e s))
    (_o : Remainder h d s m t H (s-d))
    (_g : BigHead h d s m l t u W J)
    (_ee : 0 ≤ (1/2-d)-e)
    (_side : 0 ≤ -t-1/32)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 5/16 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 13/16 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh102 := line102 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh102 := sub_nonneg.mpr valh102
  have xdl := sub_nonneg.mpr _dl
  have xvu := sub_nonneg.mpr _vu
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xd1 : 0 ≤ d-(1/2-d) := by linarith only [_dl,_du]
  obtain ⟨x,y,hv,hw,hs,hc⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw15 := line15 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_15 : 0 ≤ s-(d+((2*(h-d))+(2-2*(h+d)))/2) := by
    linarith only [hs,valv6,valw15]
  have valv3 := line3 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs3_15 : 0 ≤ s-(d+((1/2)+(2-2*(h+d)))/2) := by
    linarith only [hs,valv3,valw15]
  have reflect := _r.lowP (h-d) (by rw [max_eq_left (by linarith only [_hl])])
  linarith only [mul_nonneg xhl xh102,
    mul_nonneg xdl xvu,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvl xh102,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_Nl,
    _r.p_um,
    mul_nonneg xd1 _r.p_uv,
    mul_nonneg xd1 _r.p_um,
    mul_nonneg xd1 _side,
    mul_nonneg xd1 xs6_15,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 xs3_15,
    mul_nonneg _r.p_s1 xs6_15,
    mul_nonneg _r.p_ml xs6_15,
    mul_nonneg _r.p_N xs6_15,
    mul_nonneg _r.p_tu _ee,
    mul_nonneg _r.p_tv _ee,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _ee _side,
    mul_nonneg _ee xh102,
    mul_nonneg _ee xs6_15,
    mul_nonneg _p.p_az _p.p_sb,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_zless xs6_15,
    mul_nonneg xh102 xs3_15,
    _r.high,
    reflect,
    _r.failed,
    _p.regular,
    _r.raised,
    mul_nonneg _ee _r.p_um]

end Frankl.NearQuarter
