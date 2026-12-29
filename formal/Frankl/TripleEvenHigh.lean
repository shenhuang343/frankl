module

public import Frankl.TripleLines

/-!
# Distributed charges above the cap
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {x y h d s t a b : ℝ}

lemma proofB1 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 67/148 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 1/10 ≤ d) (_du : d ≤ 95/444)
    (_vl : 53/222 ≤ h-d) (_vu : h-d ≤ 2/5)
    (_wl : 409/740 ≤ h+d) (_wu : h+d ≤ 2/3)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v13 := line13 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w1 := line1 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y3 := line3 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s13_1 : d+(((h-d)+1/4)+((h+d)))/2 ≤ s := by
    linarith only [v13,w1,_z]
  have w40 := line40 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s13_40 : d+(((h-d)+1/4)+(5/8))/2 ≤ s := by
    linarith only [v13,w40,_z]
  have phl := sub_nonneg.mpr _hl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  linarith only [pushA,
    y3,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s13_1 scaleAV,
    mul_le_mul_of_nonneg_left s13_40 scaleAV,
    mul_nonneg phl pvu,
    mul_nonneg phl pwu,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvl]

lemma proofB2 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 21/40)
    (_dl : 1/10 ≤ d) (_du : d ≤ 1/8)
    (_vl : 3/8 ≤ h-d) (_vu : h-d ≤ 17/40)
    (_wl : 3/5 ≤ h+d) (_wu : h+d ≤ 5/8)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v19 := line19 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w21 := line21 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y3 := line3 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s19_21 : d+((5/8)+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v19,w21,_z]
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwl := sub_nonneg.mpr _wl
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushA,
    y3,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s19_21 scaleAV,
    mul_nonneg pdl pdu,
    mul_nonneg pdu pdu,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pwl pwu]

lemma proofB3 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 25/48)
    (_dl : 5/48 ≤ d) (_du : d ≤ 1/8)
    (_vl : 3/8 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 31/48)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v9 := line9 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w265 := line265 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y117 := line117 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s9_265 : d+(((h-d)+1/4)+(2*(h+d)-5/8))/2 ≤ s := by
    linarith only [v9,w265,_z]
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushA,
    y117,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s9_265 scaleAV,
    mul_nonneg pdl pdu,
    mul_nonneg pdu pdu,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pvl pwu]

lemma proofB4 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 25/48 ≤ h) (_hu : h ≤ 101/192)
    (_dl : 5/48 ≤ d) (_du : d ≤ 11/96)
    (_vl : 13/32 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 61/96)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v9 := line9 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w188 := line188 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y48 := line48 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s9_188 : d+(((h-d)+1/4)+(3*(h+d)-5/4))/2 ≤ s := by
    linarith only [v9,w188,_z]
  have y132 := line132 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have pdl := sub_nonneg.mpr _dl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  linarith only [pushA,
    y48,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s9_188 scaleAV,
    y132,
    mul_nonneg pdl pvu,
    mul_nonneg pdl pwu,
    mul_nonneg pdu pvu,
    mul_nonneg pvl pwu]

lemma proofB5 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 25/48 ≤ h) (_hu : h ≤ 101/192)
    (_dl : 13/128 ≤ d) (_du : d ≤ 5/48)
    (_vl : 5/12 ≤ h-d) (_vu : h-d ≤ 27/64)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 121/192)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v52 := line52 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w188 := line188 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y26 := line26 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s52_188 : d+((3/2-2*(h-d))+(3*(h+d)-5/4))/2 ≤ s := by
    linarith only [v52,w188,_z]
  have phu := sub_nonneg.mpr _hu
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushA,
    y26,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s52_188 scaleAV,
    mul_nonneg phu pdl,
    mul_nonneg pdl pdl,
    mul_nonneg pdl pdu,
    mul_nonneg pvl pvu,
    mul_nonneg pvu pwu]

lemma proofB6 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 67/128 ≤ h) (_hu : h ≤ 101/192)
    (_dl : 1/10 ≤ d) (_du : d ≤ 79/768)
    (_vl : 27/64 ≤ h-d) (_vu : h-d ≤ 409/960)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 241/384)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v120 := line120 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w188 := line188 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y150 := line150 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s120_188 : d+((21/32)+(3*(h+d)-5/4))/2 ≤ s := by
    linarith only [v120,w188,_z]
  have y244 := line244 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have phu := sub_nonneg.mpr _hu
  have pdl := sub_nonneg.mpr _dl
  have pwu := sub_nonneg.mpr _wu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  linarith only [pushA,
    y150,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s120_188 scaleAV,
    y244,
    mul_nonneg phu pdl,
    mul_nonneg pdl pwu,
    mul_nonneg pdu pwu,
    mul_nonneg pvl pwu]

lemma proofB7 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 101/192 ≤ h) (_hu : h ≤ 809/1536)
    (_dl : 1/10 ≤ d) (_du : d ≤ 13/128)
    (_vl : 163/384 ≤ h-d) (_vu : h-d ≤ 3277/7680)
    (_wl : 601/960 ≤ h+d) (_wu : h+d ≤ 241/384)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v434 := line434 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w188 := line188 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y150 := line150 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s434_188 : d+((193/128-2*(h-d))+(3*(h+d)-5/4))/2 ≤ s := by
    linarith only [v434,w188,_z]
  have phu := sub_nonneg.mpr _hu
  have pvl := sub_nonneg.mpr _vl
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pwu := sub_nonneg.mpr _wu
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushA,
    y150,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s434_188 scaleAV,
    mul_nonneg phu pvl,
    mul_nonneg pdl pdu,
    mul_nonneg pdl pwu,
    mul_nonneg pdu pdu,
    mul_nonneg pdu pvu]

lemma proofB8 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 809/1536 ≤ h) (_hu : h ≤ 1619/3072)
    (_dl : 1/10 ≤ d) (_du : d ≤ 155/1536)
    (_vl : 109/256 ≤ h-d) (_vu : h-d ≤ 6559/15360)
    (_wl : 4813/7680 ≤ h+d) (_wu : h+d ≤ 241/384)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v120 := line120 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w188 := line188 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y150 := line150 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s120_188 : d+((21/32)+(3*(h+d)-5/4))/2 ≤ s := by
    linarith only [v120,w188,_z]
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pwu := sub_nonneg.mpr _wu
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushA,
    y150,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s120_188 scaleAV,
    mul_nonneg pdl pdu,
    mul_nonneg pdl pwu,
    mul_nonneg pdu pdu,
    mul_nonneg pdu pwu,
    mul_nonneg pwl pwu]

lemma proofB9 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 1619/3072 ≤ h) (_hu : h ≤ 135/256)
    (_dl : 1/10 ≤ d) (_du : d ≤ 103/1024)
    (_vl : 655/1536 ≤ h-d) (_vu : h-d ≤ 41/96)
    (_wl : 9631/15360 ≤ h+d) (_wu : h+d ≤ 241/384)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushfloor := r.floor
  simp only [baseline,offset,limit] at pushfloor
  have v120 := line120 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w188 := line188 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s120_188 : d+((21/32)+(3*(h+d)-5/4))/2 ≤ s := by
    linarith only [v120,w188,_z]
  have phl := sub_nonneg.mpr _hl
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushfloor,
    s120_188,
    mul_nonneg phl pdl,
    mul_nonneg phl pdu,
    mul_nonneg pdl pdl,
    mul_nonneg pdu pwl]

lemma proofB10 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 403/768 ≤ h) (_hu : h ≤ 17/32)
    (_dl : 77/768 ≤ d) (_du : d ≤ 5/48)
    (_vl : 27/64 ≤ h-d) (_vu : h-d ≤ 41/96)
    (_wl : 241/384 ≤ h+d) (_wu : h+d ≤ 61/96)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushfloor := r.floor
  simp only [baseline,offset,limit] at pushfloor
  have v120 := line120 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w481 := line481 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s120_481 : d+((21/32)+(2*(h+d)-79/128))/2 ≤ s := by
    linarith only [v120,w481,_z]
  have pdl := sub_nonneg.mpr _dl
  have pvl := sub_nonneg.mpr _vl
  have pwl := sub_nonneg.mpr _wl
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushfloor,
    s120_481,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pwl,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pwl,
    mul_nonneg pwl pwu]

lemma proofB11 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 25/48 ≤ h) (_hu : h ≤ 67/128)
    (_dl : 5/48 ≤ d) (_du : d ≤ 41/384)
    (_vl : 5/12 ≤ h-d) (_vu : h-d ≤ 161/384)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 121/192)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v52 := line52 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w188 := line188 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y244 := line244 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s52_188 : d+((3/2-2*(h-d))+(3*(h+d)-5/4))/2 ≤ s := by
    linarith only [v52,w188,_z]
  have phu := sub_nonneg.mpr _hu
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pwu := sub_nonneg.mpr _wu
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushA,
    y244,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s52_188 scaleAV,
    mul_nonneg phu pdl,
    mul_nonneg phu pdu,
    mul_nonneg pdl pwu,
    mul_nonneg pdu pdu,
    mul_nonneg pwl pwu]

lemma proofB12 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 67/128 ≤ h) (_hu : h ≤ 203/384)
    (_dl : 5/48 ≤ d) (_du : d ≤ 7/64)
    (_vl : 5/12 ≤ h-d) (_vu : h-d ≤ 27/64)
    (_wl : 241/384 ≤ h+d) (_wu : h+d ≤ 61/96)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushfloor := r.floor
  simp only [baseline,offset,limit] at pushfloor
  have v52 := line52 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w481 := line481 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s52_481 : d+((3/2-2*(h-d))+(2*(h+d)-79/128))/2 ≤ s := by
    linarith only [v52,w481,_z]
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushfloor,
    s52_481,
    mul_nonneg pdl pdl,
    mul_nonneg pdl pdu,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pwl]

lemma proofB13 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 101/192 ≤ h) (_hu : h ≤ 17/32)
    (_dl : 5/48 ≤ d) (_du : d ≤ 41/384)
    (_vl : 27/64 ≤ h-d) (_vu : h-d ≤ 41/96)
    (_wl : 121/192 ≤ h+d) (_wu : h+d ≤ 61/96)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushfloor := r.floor
  simp only [baseline,offset,limit] at pushfloor
  have v120 := line120 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w300 := line300 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s120_300 : d+((21/32)+((h+d)+1/64))/2 ≤ s := by
    linarith only [v120,w300,_z]
  have pdl := sub_nonneg.mpr _dl
  have pwl := sub_nonneg.mpr _wl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushfloor,
    s120_300,
    mul_nonneg pdl pwl,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pwl,
    mul_nonneg pvl pvu,
    mul_nonneg pwl pwl]

lemma proofB14 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 253/480 ≤ h) (_hu : h ≤ 257/480)
    (_dl : 1/10 ≤ d) (_du : d ≤ 5/48)
    (_vl : 41/96 ≤ h-d) (_vu : h-d ≤ 209/480)
    (_wl : 301/480 ≤ h+d) (_wu : h+d ≤ 61/96)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushfloor := r.floor
  simp only [baseline,offset,limit] at pushfloor
  have v87 := line87 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w188 := line188 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s87_188 : d+((31/16-3*(h-d))+(3*(h+d)-5/4))/2 ≤ s := by
    linarith only [v87,w188,_z]
  have phl := sub_nonneg.mpr _hl
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushfloor,
    s87_188,
    mul_nonneg phl pdl,
    mul_nonneg pdl pdl,
    mul_nonneg pdl pdu,
    mul_nonneg pdu pwl]

lemma proofB15 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 25/48 ≤ h) (_hu : h ≤ 17/30)
    (_dl : 1/10 ≤ d) (_du : d ≤ 1/8)
    (_vl : 19/48 ≤ h-d) (_vu : h-d ≤ 7/15)
    (_wl : 61/96 ≤ h+d) (_wu : h+d ≤ 2/3)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushfloor := r.floor
  simp only [baseline,offset,limit] at pushfloor
  have v96 := line96 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w125 := line125 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s96_125 : d+((17/16-(h-d))+(21/32))/2 ≤ s := by
    linarith only [v96,w125,_z]
  have pdl := sub_nonneg.mpr _dl
  have pvl := sub_nonneg.mpr _vl
  have pwl := sub_nonneg.mpr _wl
  have pdu := sub_nonneg.mpr _du
  linarith only [pushfloor,
    s96_125,
    mul_nonneg pdl pdl,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pwl,
    mul_nonneg pdu pwl]

lemma proofB16 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 25/48)
    (_dl : 1/8 ≤ d) (_du : d ≤ 7/48)
    (_vl : 17/48 ≤ h-d) (_vu : h-d ≤ 19/48)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 31/48)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v4 := line4 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w265 := line265 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y11 := line11 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s4_265 : d+((1-(h-d))+(2*(h+d)-5/8))/2 ≤ s := by
    linarith only [v4,w265,_z]
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pvu := sub_nonneg.mpr _vu
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushA,
    y11,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s4_265 scaleAV,
    mul_nonneg pdl pdu,
    mul_nonneg pdl pvu,
    mul_nonneg pdl pwl,
    mul_nonneg pdu pwl,
    mul_nonneg pvu pwl]

lemma proofB17 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 13/24)
    (_dl : 1/8 ≤ d) (_du : d ≤ 1/6)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 31/48 ≤ h+d) (_wu : h+d ≤ 2/3)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushfloor := r.floor
  simp only [baseline,offset,limit] at pushfloor
  have v4 := line4 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w70 := line70 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s4_70 : d+((1-(h-d))+(21/16-(h+d)))/2 ≤ s := by
    linarith only [v4,w70,_z]
  have v19 := line19 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have s19_70 : d+((5/8)+(21/16-(h+d)))/2 ≤ s := by
    linarith only [v19,w70,_z]
  have pdl := sub_nonneg.mpr _dl
  have pwl := sub_nonneg.mpr _wl
  have pdu := sub_nonneg.mpr _du
  linarith only [pushfloor,
    s4_70,
    s19_70,
    mul_nonneg pdl pwl,
    mul_nonneg pdu pwl]

lemma proofB18 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 67/148 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 41/111 ≤ d) (_du : d ≤ 11/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 365/444 ≤ h+d) (_wu : h+d ≤ 11/12)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushtop := r.top
  simp only [special,baseline,offset,limit] at pushtop
  have v25 := line25 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w17 := line17 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s25_17 : d+((4*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v25,w17,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  linarith only [pushtop,
    s25_17,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pvl]

lemma proofB19 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 13/24)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushtop := r.top
  simp only [special,baseline,offset,limit] at pushtop
  have v25 := line25 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w53 := line53 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s25_53 : d+((4*(h-d))+(4-4*(h+d)))/2 ≤ s := by
    linarith only [v25,w53,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have phu := sub_nonneg.mpr _hu
  have pdu := sub_nonneg.mpr _du
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushtop,
    s25_53,
    mul_nonneg phl pvl,
    mul_nonneg phu pvl,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pvu]

lemma proofB20 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 67/148 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 11/24)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 1/3)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 1)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushtop := r.top
  simp only [special,baseline,offset,limit] at pushtop
  have pushA := r.even
  simp only [margin,gap,offset,limit] at pushA
  have scaleAW : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)/2-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v6 := line6 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w15 := line15 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s6_15 : d+((2*(h-d))+(2-2*(h+d)))/2 ≤ s := by
    linarith only [v6,w15,_z]
  have v7 := line7 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have s7_15 : d+(((h-d)+1/4)+(2-2*(h+d)))/2 ≤ s := by
    linarith only [v7,w15,_z]
  have phl := sub_nonneg.mpr _hl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushtop,
    s6_15,
    pushA,
    _mom.improved,
    mul_le_mul_of_nonneg_left s6_15 scaleAW,
    mul_le_mul_of_nonneg_left s7_15 scaleAW,
    mul_nonneg phl pvu,
    mul_nonneg pdl pwl,
    mul_nonneg pvu pwl]

lemma proofB21 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 1/2 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/10 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/3 ≤ h-d) (_vu : h-d ≤ 17/30)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 1)
    (r : EvenLoss h s t d (67/148)) : False := by
  have pushfloor := r.floor
  simp only [baseline,offset,limit] at pushfloor
  have v4 := line4 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w15 := line15 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s4_15 : d+((1-(h-d))+(2-2*(h+d)))/2 ≤ s := by
    linarith only [v4,w15,_z]
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushfloor,
    s4_15,
    mul_nonneg pdl pdl,
    mul_nonneg pdl pdu,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pwl]

lemma zoneB (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (mom : Moments h s t d y) (g : Admissible (2*d) y)
    (z : s = d+(a+b)/2)
    (_l : 67/148 ≤ h) (_u : h ≤ 2/3) (_m : 1/10 ≤ d) (_n : d ≤ h) (_bnd : h+d ≤ 1)
    (r : EvenLoss h s t d (67/148)) : False := by
  rcases le_total (h+d) (2/3) with cut2|cut2
  · rcases le_total (h) (1/2) with cut4|cut4
    · exact proofB1 e f mom g z (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
    · rcases le_total (h+d) (5/8) with cut6|cut6
      · exact proofB2 e f mom g z (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
      · rcases le_total (d) (1/8) with cut8|cut8
        · rcases le_total (h) (25/48) with cut10|cut10
          · exact proofB3 e f mom g z (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
          · rcases le_total (h+d) (61/96) with cut12|cut12
            · rcases le_total (h-d) (5/12) with cut14|cut14
              · exact proofB4 e f mom g z (by linarith) (by linarith) (by linarith)
                  (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
              · rcases le_total (h-d) (41/96) with cut16|cut16
                · rcases le_total (d) (5/48) with cut18|cut18
                  · rcases le_total (h-d) (27/64) with cut20|cut20
                    · exact proofB5 e f mom g z (by linarith) (by linarith) (by linarith)
                        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                    · rcases le_total (h+d) (241/384) with cut22|cut22
                      · rcases le_total (h) (101/192) with cut24|cut24
                        · exact proofB6 e f mom g z (by linarith) (by linarith) (by linarith)
                            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                        · rcases le_total (h) (809/1536) with cut26|cut26
                          · exact proofB7 e f mom g z (by linarith) (by linarith) (by linarith)
                              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                          · rcases le_total (h) (1619/3072) with cut28|cut28
                            · exact proofB8 e f mom g z (by linarith) (by linarith) (by linarith)
                                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                            · exact proofB9 e f mom g z (by linarith) (by linarith) (by linarith)
                                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                      · exact proofB10 e f mom g z (by linarith) (by linarith) (by linarith)
                          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                  · rcases le_total (h-d) (27/64) with cut20|cut20
                    · rcases le_total (h) (67/128) with cut22|cut22
                      · exact proofB11 e f mom g z (by linarith) (by linarith) (by linarith)
                          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                      · exact proofB12 e f mom g z (by linarith) (by linarith) (by linarith)
                          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                    · exact proofB13 e f mom g z (by linarith) (by linarith) (by linarith)
                        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
                · exact proofB14 e f mom g z (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
            · exact proofB15 e f mom g z (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
        · rcases le_total (h+d) (31/48) with cut10|cut10
          · exact proofB16 e f mom g z (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
          · exact proofB17 e f mom g z (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
  · rcases le_total (h-d) (1/3) with cut4|cut4
    · rcases le_total (h-d) (1/12) with cut6|cut6
      · rcases le_total (h+d) (11/12) with cut8|cut8
        · exact proofB18 e f mom g z (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
        · exact proofB19 e f mom g z (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact proofB20 e f mom g z (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact proofB21 e f mom g z (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.TripleFC
