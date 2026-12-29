module

public import Frankl.TripleLines

/-!
# Distributed charges below the cap
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {x y h d s t a b : ℝ}

lemma proofA1 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 1/10 ≤ d) (_du : d ≤ 1/6)
    (_vl : 43/444 ≤ h-d) (_vu : h-d ≤ 261/740)
    (_wl : 269/740 ≤ h+d) (_wu : h+d ≤ 275/444)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v13 := line13 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w1 := line1 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y7 := line7 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s13_1 : d+(((h-d)+1/4)+((h+d)))/2 ≤ s := by
    linarith only [v13,w1,_z]
  have w3 := line3 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y3 := line3 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s13_3 : d+(((h-d)+1/4)+(1/2))/2 ≤ s := by
    linarith only [v13,w3,_z]
  have phl := sub_nonneg.mpr _hl
  have phu := sub_nonneg.mpr _hu
  have pdl := sub_nonneg.mpr _dl
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushA,
    y7,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s13_1 scaleAV,
    y3,
    mul_le_mul_of_nonneg_left s13_3 scaleAV,
    mul_nonneg phl phu,
    mul_nonneg pdl pdl,
    mul_nonneg pdl pvu]

lemma proofA2 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 1/6 ≤ d) (_du : d ≤ 11/48)
    (_vl : 61/1776 ≤ h-d) (_vu : h-d ≤ 127/444)
    (_wl : 191/444 ≤ h+d) (_wu : h+d ≤ 1211/1776)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v6 := line6 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w4 := line4 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y19 := line19 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s6_4 : d+((2*(h-d))+(1-(h+d)))/2 ≤ s := by
    linarith only [v6,w4,_z]
  have phu := sub_nonneg.mpr _hu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  linarith only [pushA,
    y19,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s6_4 scaleAV,
    mul_nonneg phu pdu,
    mul_nonneg phu pvl,
    mul_nonneg pdu pdu,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvl]

lemma proofA3 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 29/96)
    (_dl : 11/48 ≤ d) (_du : d ≤ 15/64)
    (_vl : 69/2368 ≤ h-d) (_vu : h-d ≤ 7/96)
    (_wl : 875/1776 ≤ h+d) (_wu : h+d ≤ 17/32)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v56 := line56 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w4 := line4 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y31 := line31 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s56_4 : d+((3*(h-d)+1/16)+(1-(h+d)))/2 ≤ s := by
    linarith only [v56,w4,_z]
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushA,
    y31,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s56_4 scaleAV,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pvu,
    mul_nonneg pdu pwu,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pwu]

lemma proofA4 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 17/64)
    (_dl : 15/64 ≤ d) (_du : d ≤ 35/148)
    (_vl : 1/37 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 1179/2368 ≤ h+d) (_wu : h+d ≤ 1/2)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v56 := line56 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w313 := line313 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y60 := line60 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s56_313 : d+((3*(h-d)+1/16)+(3-5*(h+d)))/2 ≤ s := by
    linarith only [v56,w313,_z]
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushA,
    y60,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s56_313 scaleAV,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pvl pwu,
    mul_nonneg pvu pwu,
    mul_nonneg pwu pwu]

lemma proofA5 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 17/64)
    (_dl : 431/1776 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/74 ≤ h-d) (_vu : h-d ≤ 1/48)
    (_wl : 899/1776 ≤ h+d) (_wu : h+d ≤ 33/64)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v145 := line145 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w417 := line417 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s145_417 : d+((6*(h-d))+(3*(h+d)-63/64))/2 ≤ s := by
    linarith only [v145,w417,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pdu := sub_nonneg.mpr _du
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushA,
    _mom.improved,
    mul_le_mul_of_nonneg_left s145_417 scaleAW,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdu pwl,
    mul_nonneg pvl pwl,
    mul_nonneg pvu pwl]

lemma proofA6 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 17/64)
    (_dl : 15/64 ≤ d) (_du : d ≤ 47/192)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 49/96)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v56 := line56 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w447 := line447 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y137 := line137 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s56_447 : d+((3*(h-d)+1/16)+(5*(h+d)-2))/2 ≤ s := by
    linarith only [v56,w447,_z]
  have phl := sub_nonneg.mpr _hl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushA,
    y137,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s56_447 scaleAV,
    _mom.improved,
    mul_le_mul_of_nonneg_left s56_447 scaleAW,
    mul_nonneg phl pdu,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pvl pvl]

lemma proofA7 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 17/64 ≤ h) (_hu : h ≤ 13/48)
    (_dl : 47/192 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/64 ≤ h-d) (_vu : h-d ≤ 1/48)
    (_wl : 49/96 ≤ h+d) (_wu : h+d ≤ 25/48)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v145 := line145 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w234 := line234 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s145_234 : d+((6*(h-d))+(2*(h+d)-15/32))/2 ≤ s := by
    linarith only [v145,w234,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushA,
    _mom.improved,
    mul_le_mul_of_nonneg_left s145_234 scaleAW,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pwl]

lemma proofA8 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 17/64 ≤ h) (_hu : h ≤ 13/48)
    (_dl : 15/64 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 25/48)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v56 := line56 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w266 := line266 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y31 := line31 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s56_266 : d+((3*(h-d)+1/16)+(4*(h+d)-3/2))/2 ≤ s := by
    linarith only [v56,w266,_z]
  have phl := sub_nonneg.mpr _hl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushA,
    y31,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s56_266 scaleAV,
    _mom.improved,
    mul_le_mul_of_nonneg_left s56_266 scaleAW,
    mul_nonneg phl pdu,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pvl pvl]

lemma proofA9 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 13/48 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 23/96 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/48 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 49/96 ≤ h+d) (_wu : h+d ≤ 17/32)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v56 := line56 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w234 := line234 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s56_234 : d+((3*(h-d)+1/16)+(2*(h+d)-15/32))/2 ≤ s := by
    linarith only [v56,w234,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  linarith only [pushA,
    _mom.improved,
    mul_le_mul_of_nonneg_left s56_234 scaleAW,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvu,
    mul_nonneg pvl pvu]

lemma proofA10 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 9/32)
    (_dl : 1/4 ≤ d) (_du : d ≤ 17/64)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 19/37 ≤ h+d) (_wu : h+d ≤ 17/32)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v64 := line64 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w234 := line234 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s64_234 : d+((5*(h-d))+(2*(h+d)-15/32))/2 ≤ s := by
    linarith only [v64,w234,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  linarith only [pushA,
    _mom.improved,
    mul_le_mul_of_nonneg_left s64_234 scaleAW,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pvu]

lemma proofA11 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 17/64 ≤ h) (_hu : h ≤ 19/64)
    (_dl : 15/64 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/32 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 17/32)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v56 := line56 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w71 := line71 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y31 := line31 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s56_71 : d+((3*(h-d)+1/16)+(3*(h+d)-1))/2 ≤ s := by
    linarith only [v56,w71,_z]
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwl := sub_nonneg.mpr _wl
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushA,
    y31,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s56_71 scaleAV,
    _mom.improved,
    mul_le_mul_of_nonneg_left s56_71 scaleAW,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pwl pwu]

lemma proofA12 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 17/64 ≤ h) (_hu : h ≤ 5/16)
    (_dl : 11/48 ≤ d) (_du : d ≤ 13/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 17/32 ≤ h+d) (_wu : h+d ≤ 13/24)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v25 := line25 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w71 := line71 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s25_71 : d+((4*(h-d))+(3*(h+d)-1))/2 ≤ s := by
    linarith only [v25,w71,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pwl := sub_nonneg.mpr _wl
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushA,
    _mom.improved,
    mul_le_mul_of_nonneg_left s25_71 scaleAW,
    mul_nonneg phl pvl,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pwl,
    mul_nonneg pvl pwl,
    mul_nonneg pvu pwl]

lemma proofA13 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 13/48 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 11/48 ≤ d) (_du : d ≤ 7/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 7/48)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 2/3)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v2 := line2 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w40 := line40 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s2_40 : d+((3*(h-d))+(5/8))/2 ≤ s := by
    linarith only [v2,w40,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pdl := sub_nonneg.mpr _dl
  have pwl := sub_nonneg.mpr _wl
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushA,
    _mom.improved,
    mul_le_mul_of_nonneg_left s2_40 scaleAW,
    mul_nonneg phl pvl,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pwl,
    mul_nonneg pvl pwl,
    mul_nonneg pvu pwl]

lemma proofA14 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 11/48 ≤ d) (_du : d ≤ 7/24)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 397/1776)
    (_wl : 29/48 ≤ h+d) (_wu : h+d ≤ 661/888)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v7 := line7 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w21 := line21 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y4 := line4 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s7_21 : d+(((h-d)+1/4)+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v7,w21,_z]
  have phu := sub_nonneg.mpr _hu
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushA,
    y4,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s7_21 scaleAV,
    _mom.improved,
    mul_le_mul_of_nonneg_left s7_21 scaleAW,
    mul_nonneg phu pvl,
    mul_nonneg phu pvu,
    mul_nonneg phu pwu,
    mul_nonneg pvu pvu]

lemma proofA15 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 7/24 ≤ d) (_du : d ≤ 67/148)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 143/888)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 67/74)
    (r : EvenLoss h s t d h) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v2 := line2 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w35 := line35 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s2_35 : d+((3*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v2,w35,_z]
  have phl := sub_nonneg.mpr _hl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwl := sub_nonneg.mpr _wl
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushA,
    _mom.improved,
    mul_le_mul_of_nonneg_left s2_35 scaleAW,
    mul_nonneg phl phl,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pvl pwl,
    mul_nonneg pwu pwu]

lemma zoneA (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (mom : Moments h s t d y) (g : Admissible (2*d) y)
    (z : s = d+(a+b)/2)
    (_l : 39/148 ≤ h) (_u : h ≤ 67/148) (_m : 1/10 ≤ d) (_n : d ≤ h) (_bnd : h+d ≤ 1)
    (r : EvenLoss h s t d h) : False := by
  rcases le_total (d) (7/24) with cut2|cut2
  · rcases le_total (d) (1/6) with cut4|cut4
    · exact proofA1 e f mom g z (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
    · rcases le_total (d) (11/48) with cut6|cut6
      · exact proofA2 e f mom g z (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
      · rcases le_total (h) (3/8) with cut8|cut8
        · rcases le_total (h+d) (13/24) with cut10|cut10
          · rcases le_total (h+d) (17/32) with cut12|cut12
            · rcases le_total (d) (15/64) with cut14|cut14
              · exact proofA3 e f mom g z (by linarith) (by linarith) (by linarith)
                  (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
              · rcases le_total (h-d) (1/32) with cut16|cut16
                · rcases le_total (d) (1/4) with cut18|cut18
                  · rcases le_total (h) (13/48) with cut20|cut20
                    · rcases le_total (h+d) (1/2) with cut22|cut22
                      · exact proofA4 e f mom g z (by linarith) (by linarith) (by linarith)
                          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                      · rcases le_total (h) (17/64) with cut24|cut24
                        · rcases le_total (h-d) (1/48) with cut26|cut26
                          · exact proofA5 e f mom g z (by linarith) (by linarith) (by linarith)
                              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                          · exact proofA6 e f mom g z (by linarith) (by linarith) (by linarith)
                              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                        · rcases le_total (h-d) (1/48) with cut26|cut26
                          · exact proofA7 e f mom g z (by linarith) (by linarith) (by linarith)
                              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                          · exact proofA8 e f mom g z (by linarith) (by linarith) (by linarith)
                              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                    · exact proofA9 e f mom g z (by linarith) (by linarith) (by linarith)
                        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                  · exact proofA10 e f mom g z (by linarith) (by linarith) (by linarith)
                      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                · exact proofA11 e f mom g z (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
            · exact proofA12 e f mom g z (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
          · exact proofA13 e f mom g z (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
        · exact proofA14 e f mom g z (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
  · exact proofA15 e f mom g z (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.TripleFC
