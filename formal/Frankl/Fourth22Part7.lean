module

public import Frankl.FourthLines

/-!
# Large maximum and second interval, part 7
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

set_option maxHeartbeats 4000000 in
lemma cell22x37
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 7/12 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 23/24) : False := by
  have xhl := sub_nonneg.mpr _hl
  have xdl := sub_nonneg.mpr _dl
  have xdu := sub_nonneg.mpr _du
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have valh21 := line21 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh21 := sub_nonneg.mpr valh21
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw53 := line53 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_53 : 0 ≤ s-(d+((3*(h-d)-1/4)+(4-4*(h+d)))/2) := by
    linarith only [hs,valv11,valw53]
  have valw45 := line45 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_45 : 0 ≤ s-(d+((3*(h-d)-1/4)+(17/8-2*(h+d)))/2) := by
    linarith only [hs,valv11,valw45]
  have valw107 := line107 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_107 : 0 ≤ s-(d+((3*(h-d)-1/4)+(49/16-3*(h+d)))/2) := by
    linarith only [hs,valv11,valw107]
  linarith only [mul_nonneg xhl _r.p_joint,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _r.p_Nu,
    mul_nonneg xvl _r.p_tv,
    mul_nonneg xvl _r.p_joint,
    mul_nonneg xwu _r.p_tl,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu xh21,
    mul_nonneg xwu xs11_53,
    _r.p_N,
    _r.p_tu,
    xs11_45,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d3 _r.p_N,
    mul_nonneg _r.p_d3 xs11_45,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_ml xs11_45,
    mul_nonneg _r.p_N xs11_45,
    mul_nonneg _r.p_tl xs11_45,
    mul_nonneg _r.p_tv xs11_53,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xh21,
    mul_nonneg _p.p_br xs11_45,
    mul_nonneg _p.p_br xs11_107,
    mul_nonneg _r.p_joint xs11_53,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell22x38
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 29/48 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 47/48) : False := by
  have xhu := sub_nonneg.mpr _hu
  have valh389 := line389 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh389 := sub_nonneg.mpr valh389
  have xdu := sub_nonneg.mpr _du
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_122 : 0 ≤ s-(d+((3*(h-d)-1/4)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv11,valw122]
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have valw107 := line107 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_107 : 0 ≤ s-(d+((3*(h-d)-1/4)+(49/16-3*(h+d)))/2) := by
    linarith only [hs,valv11,valw107]
  linarith only [mul_nonneg xhu _r.p_Nl,
    mul_nonneg xhu xh389,
    mul_nonneg xdu _r.p_d1,
    mul_nonneg xdu _r.p_s1,
    mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu xs11_122,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl _r.p_joint,
    _r.p_N,
    _r.p_tu,
    xs11_107,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_d2 xs11_107,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_ml xh389,
    mul_nonneg _r.p_ml xs11_107,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv xs11_122,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_joint xh389,
    mul_nonneg _r.p_joint xs11_122,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell22x39
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 29/48 ≤ h) (_hu : h ≤ 5/8)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhu := sub_nonneg.mpr _hu
  have xwl := sub_nonneg.mpr _wl
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv79 := line79 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs79_122 : 0 ≤ s-(d+((4*(h-d)-1/2)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv79,valw122]
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwu := sub_nonneg.mpr _wu
  have xvu := sub_nonneg.mpr _vu
  have valh389 := line389 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh389 := sub_nonneg.mpr valh389
  linarith only [mul_nonneg xhu xwl,
    mul_nonneg xhu _r.p_ul,
    mul_nonneg xhu xs79_122,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl xwu,
    mul_nonneg xvl _r.p_s1,
    mul_nonneg xvl _p.p_sb,
    mul_nonneg xvu _r.p_N,
    mul_nonneg xwl _r.p_uv,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl _p.p_ar,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu _p.p_az,
    mul_nonneg xwu _p.p_br,
    _r.p_N,
    _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_s0 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 _p.p_ar,
    mul_nonneg _r.p_ml xh389,
    mul_nonneg _r.p_ml xs79_122,
    mul_nonneg _r.p_Nl _p.p_sb,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv xs79_122,
    mul_nonneg _r.p_ul _p.p_sa,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_br xh389,
    mul_nonneg _p.p_ab xs79_122,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell22x40
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 5/8 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 13/48 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdu := sub_nonneg.mpr _du
  have xvu := sub_nonneg.mpr _vu
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv28 := line28 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs28_122 : 0 ≤ s-(d+(((h-d)+5/16)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv28,valw122]
  have valh265 := line265 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh265 := sub_nonneg.mpr valh265
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs11_122 : 0 ≤ s-(d+((3*(h-d)-1/4)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv11,valw122]
  have valv74 := line74 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs74_122 : 0 ≤ s-(d+((2*(h-d)+1/32)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv74,valw122]
  linarith only [mul_nonneg xdu _r.p_ml,
    mul_nonneg xdu _r.p_ul,
    mul_nonneg xvu _r.p_Nl,
    mul_nonneg xvu _r.p_uv,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl _r.p_joint,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s0 _p.p_br,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 xs28_122,
    mul_nonneg _r.p_ml xh265,
    mul_nonneg _r.p_ml xs28_122,
    mul_nonneg _r.p_N xh265,
    mul_nonneg _r.p_tu _p.p_sb,
    mul_nonneg _r.p_tv xs11_122,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_sb xs11_122,
    mul_nonneg _p.p_bz xh265,
    mul_nonneg _p.p_br xs11_122,
    mul_nonneg _p.p_br xs28_122,
    mul_nonneg _r.p_joint xs11_122,
    mul_nonneg _r.p_joint xs28_122,
    mul_nonneg xh265 xh265,
    mul_nonneg xh265 xs28_122,
    mul_nonneg xh265 xs74_122,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell22x41
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 5/8 ≤ h) (_hu : h ≤ 31/48)
    (_dl : 17/48 ≤ d) (_du : d ≤ 3/8)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 7/24)
    (_wl : 47/48 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xhl := sub_nonneg.mpr _hl
  have valh265 := line265 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh265 := sub_nonneg.mpr valh265
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xvu := sub_nonneg.mpr _vu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv11 := line11 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw255 := line255 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs11_255 : 0 ≤ s-(d+((3*(h-d)-1/4)+(6-6*(h+d)))/2) := by
    linarith only [hs,valv11,valw255]
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  linarith only [xhl,
    mul_nonneg xhl _r.p_s1,
    mul_nonneg xhl _r.p_joint,
    mul_nonneg xhl xh265,
    mul_nonneg xdl _r.p_uv,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xvl _p.p_az,
    mul_nonneg xvl _p.p_br,
    mul_nonneg xvu xs11_255,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl xh265,
    mul_nonneg xwu _r.p_Nl,
    _r.p_N,
    _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_N,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 _p.p_ar,
    mul_nonneg _r.p_s1 xs11_255,
    mul_nonneg _r.p_ml _p.p_sa,
    mul_nonneg _r.p_ml xh265,
    mul_nonneg _r.p_N xh265,
    mul_nonneg _r.p_N xs11_255,
    mul_nonneg _r.p_tv xs11_255,
    mul_nonneg _r.p_ul xh265,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _p.p_bz xh265,
    mul_nonneg _p.p_br xs11_255,
    mul_nonneg xh265 xs11_255,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

set_option maxHeartbeats 4000000 in
lemma cell22x42
    (_r : Data h d (1/2-d) s m l N t u W H J)
    (_p : Next h d (1/2-d) s m t a b H)
    (_g : Large h d s m l t u W H J (nextScale d (1/2-d) s))
    (_hl : 5/8 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/3 ≤ d) (_du : d ≤ 17/48)
    (_vl : 7/24 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 23/24 ≤ h+d) (_wu : h+d ≤ 1) : False := by
  have xdl := sub_nonneg.mpr _dl
  have xvl := sub_nonneg.mpr _vl
  have xwl := sub_nonneg.mpr _wl
  have xwu := sub_nonneg.mpr _wu
  obtain ⟨x,y,hv,hw,hs⟩ := _r.sides
  have valv6 := line6 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have valw122 := line122 hw (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have xs6_122 : 0 ≤ s-(d+((2*(h-d))+(5-5*(h+d)))/2) := by
    linarith only [hs,valv6,valw122]
  have valv19 := line19 hv (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have xs19_122 : 0 ≤ s-(d+((5/8)+(5-5*(h+d)))/2) := by
    linarith only [hs,valv19,valw122]
  have valh1 := line1 _r.profile (by linarith only [_hl,_hu]) (by linarith only [_hl,_hu])
  have xh1 := sub_nonneg.mpr valh1
  linarith only [mul_nonneg xdl _r.p_uv,
    mul_nonneg xdl _r.p_joint,
    mul_nonneg xvl _r.p_ml,
    mul_nonneg xwl _r.p_um,
    mul_nonneg xwl _r.p_joint,
    mul_nonneg xwu _r.p_ul,
    mul_nonneg xwu xs6_122,
    _r.p_N,
    _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_tu,
    mul_nonneg _r.p_d1 _r.p_um,
    mul_nonneg _r.p_s1 _r.p_N,
    mul_nonneg _r.p_s1 _r.p_Nl,
    mul_nonneg _r.p_s1 _r.p_tu,
    mul_nonneg _r.p_s1 _r.p_uv,
    mul_nonneg _r.p_s1 _r.p_um,
    mul_nonneg _r.p_s1 xs19_122,
    mul_nonneg _r.p_ml xh1,
    mul_nonneg _r.p_ml xs19_122,
    mul_nonneg _r.p_N xh1,
    mul_nonneg _r.p_tl xh1,
    mul_nonneg _r.p_tv xs6_122,
    mul_nonneg _r.p_ul xh1,
    mul_nonneg _r.p_uv xs6_122,
    mul_nonneg _r.p_um _p.p_sb,
    mul_nonneg _p.p_sa _p.p_br,
    mul_nonneg _p.p_ar _p.p_sb,
    mul_nonneg _r.p_joint xs6_122,
    mul_nonneg xh1 xh1,
    _r.failed,
    _p.regular,
    _r.raised,
    _r.lowF,
    _g.twice]

end Frankl.QuarterFC
