module

public import Frankl.LowRegion

/-!
# The middle interval of the column price
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC

variable {x y h d s a b : ℝ}

lemma cellB1 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (hu : h ≤ 33/80)
    (dl : 3/16 ≤ d) (du : d ≤ 11/48)
    (vl : 7/48 ≤ h-d) (vu : h-d ≤ 3/16)
    (wl : 9/16 ≤ h+d) (wu : h+d ≤ 77/120)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have least := r.least
  have v48 := line48 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w1 := line1 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y19 := line19 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s48_1 : d+(((h-d)+5/16)+((h+d)))/2 ≤ s := by
    linarith only [v48,w1,z]
  have phu := sub_nonneg.mpr hu
  have pdl := sub_nonneg.mpr dl
  have pvu := sub_nonneg.mpr vu
  have pdu := sub_nonneg.mpr du
  linarith only [regular,
    y19,
    mul_le_mul_of_nonneg_left s48_1 scale,
    least,
    s48_1,
    mul_nonneg phu phu,
    mul_nonneg pdl pvu,
    mul_nonneg pdu pvu]

lemma cellB2 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 33/80)
    (dl : 11/48 ≤ d) (du : d ≤ 7/24)
    (vl : 1/12 ≤ h-d) (vu : h-d ≤ 11/60)
    (wl : 29/48 ≤ h+d) (wu : h+d ≤ 169/240)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have least := r.least
  have v38 := line38 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w40 := line40 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s38_40 : d+((2*(h-d)+1/8)+(5/8))/2 ≤ s := by
    linarith only [v38,w40,z]
  have pdl := sub_nonneg.mpr dl
  have pvl := sub_nonneg.mpr vl
  have pwl := sub_nonneg.mpr wl
  have pdu := sub_nonneg.mpr du
  have pvu := sub_nonneg.mpr vu
  linarith only [least,
    s38_40,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pwl,
    mul_nonneg pdu pvu,
    mul_nonneg pvl pvu,
    mul_nonneg pvu pvu]

lemma cellB3 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (hu : h ≤ 79/192)
    (dl : 1/6 ≤ d) (du : d ≤ 13/64)
    (vl : 3/16 ≤ h-d) (vu : h-d ≤ 11/48)
    (wl : 13/24 ≤ h+d) (wu : h+d ≤ 19/32)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v48 := line48 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w197 := line197 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y4 := line4 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s48_197 : d+(((h-d)+5/16)+((h+d)+1/16))/2 ≤ s := by
    linarith only [v48,w197,z]
  have phu := sub_nonneg.mpr hu
  have pdu := sub_nonneg.mpr du
  have pvu := sub_nonneg.mpr vu
  have pvl := sub_nonneg.mpr vl
  have pwu := sub_nonneg.mpr wu
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s48_197 scale,
    mul_nonneg phu pdu,
    mul_nonneg pdu pvu,
    mul_nonneg pvl pwu,
    mul_nonneg pvu pvu,
    mul_nonneg pvu pwu]

lemma cellB4 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 25/64 ≤ h) (hu : h ≤ 33/80)
    (dl : 37/192 ≤ d) (du : d ≤ 5/24)
    (vl : 3/16 ≤ h-d) (vu : h-d ≤ 5/24)
    (wl : 19/32 ≤ h+d) (wu : h+d ≤ 149/240)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v26 := line26 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w21 := line21 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y9 := line9 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s26_21 : d+((2*(h-d)+1/8)+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v26,w21,z]
  have phu := sub_nonneg.mpr hu
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pwu := sub_nonneg.mpr wu
  linarith only [regular,
    y9,
    mul_le_mul_of_nonneg_left s26_21 scale,
    mul_nonneg phu pdl,
    mul_nonneg phu pdu,
    mul_nonneg phu pvl,
    mul_nonneg pvu pvu,
    mul_nonneg pwu pwu]

lemma cellB5 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 77/192 ≤ h) (hu : h ≤ 79/192)
    (dl : 3/16 ≤ d) (du : d ≤ 19/96)
    (vl : 5/24 ≤ h-d) (vu : h-d ≤ 7/32)
    (wl : 19/32 ≤ h+d) (wu : h+d ≤ 29/48)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v117 := line117 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w127 := line127 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y254 := line254 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s117_127 : d+((3/4-(h-d))+((h+d)+1/16))/2 ≤ s := by
    linarith only [v117,w127,z]
  have phu := sub_nonneg.mpr hu
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pdl := sub_nonneg.mpr dl
  have pvu := sub_nonneg.mpr vu
  linarith only [regular,
    y254,
    mul_le_mul_of_nonneg_left s117_127 scale,
    mul_nonneg phu pdu,
    mul_nonneg phu pvl,
    mul_nonneg pdl pvu,
    mul_nonneg pdu pvu,
    mul_nonneg pvu pvu]

lemma cellB6 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 13/32 ≤ h) (hu : h ≤ 33/80)
    (dl : 37/192 ≤ d) (du : d ≤ 49/240)
    (vl : 5/24 ≤ h-d) (vu : h-d ≤ 7/32)
    (wl : 29/48 ≤ h+d) (wu : h+d ≤ 37/60)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v117 := line117 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w389 := line389 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y120 := line120 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s117_389 : d+((3/4-(h-d))+(15/8-2*(h+d)))/2 ≤ s := by
    linarith only [v117,w389,z]
  have phu := sub_nonneg.mpr hu
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pvu := sub_nonneg.mpr vu
  linarith only [regular,
    y120,
    mul_le_mul_of_nonneg_left s117_389 scale,
    mul_nonneg phu pdl,
    mul_nonneg phu pdu,
    mul_nonneg phu pvu,
    mul_nonneg pdl pvu,
    mul_nonneg pdu pvu]

lemma cellB7 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 13/32 ≤ h) (hu : h ≤ 33/80)
    (dl : 35/192 ≤ d) (du : d ≤ 3/16)
    (vl : 7/32 ≤ h-d) (vu : h-d ≤ 11/48)
    (wl : 19/32 ≤ h+d) (wu : h+d ≤ 3/5)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v48 := line48 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w127 := line127 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y86 := line86 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s48_127 : d+(((h-d)+5/16)+((h+d)+1/16))/2 ≤ s := by
    linarith only [v48,w127,z]
  have phu := sub_nonneg.mpr hu
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pdu := sub_nonneg.mpr du
  have pwu := sub_nonneg.mpr wu
  linarith only [regular,
    y86,
    mul_le_mul_of_nonneg_left s48_127 scale,
    mul_nonneg phu pvl,
    mul_nonneg phu pvu,
    mul_nonneg pdu pvl,
    mul_nonneg pvu pwu,
    mul_nonneg pwu pwu]

lemma cellB8 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 13/32 ≤ h) (hu : h ≤ 33/80)
    (dl : 3/16 ≤ d) (du : d ≤ 37/192)
    (vl : 7/32 ≤ h-d) (vu : h-d ≤ 9/40)
    (wl : 19/32 ≤ h+d) (wu : h+d ≤ 29/48)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v48 := line48 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w127 := line127 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y186 := line186 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s48_127 : d+(((h-d)+5/16)+((h+d)+1/16))/2 ≤ s := by
    linarith only [v48,w127,z]
  have phl := sub_nonneg.mpr hl
  have pdl := sub_nonneg.mpr dl
  have pvu := sub_nonneg.mpr vu
  have pvl := sub_nonneg.mpr vl
  have pdu := sub_nonneg.mpr du
  linarith only [regular,
    y186,
    mul_le_mul_of_nonneg_left s48_127 scale,
    mul_nonneg phl pdl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pvu,
    mul_nonneg pvu pvu]

lemma cellB9 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 79/192 ≤ h) (hu : h ≤ 33/80)
    (dl : 23/120 ≤ d) (du : d ≤ 31/160)
    (vl : 7/32 ≤ h-d) (vu : h-d ≤ 53/240)
    (wl : 29/48 ≤ h+d) (wu : h+d ≤ 97/160)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v48 := line48 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w389 := line389 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y514 := line514 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s48_389 : d+(((h-d)+5/16)+(15/8-2*(h+d)))/2 ≤ s := by
    linarith only [v48,w389,z]
  have phu := sub_nonneg.mpr hu
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  linarith only [regular,
    y514,
    mul_le_mul_of_nonneg_left s48_389 scale,
    mul_nonneg phu pdu,
    mul_nonneg phu pvl,
    mul_nonneg phu pvu,
    mul_nonneg pdu pvu,
    mul_nonneg pvu pvu]

lemma cellB10 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 19/48 ≤ h) (hu : h ≤ 33/80)
    (dl : 5/24 ≤ d) (du : d ≤ 7/32)
    (vl : 3/16 ≤ h-d) (vu : h-d ≤ 49/240)
    (wl : 29/48 ≤ h+d) (wu : h+d ≤ 5/8)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v26 := line26 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w389 := line389 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y52 := line52 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s26_389 : d+((2*(h-d)+1/8)+(15/8-2*(h+d)))/2 ≤ s := by
    linarith only [v26,w389,z]
  have phl := sub_nonneg.mpr hl
  have pwu := sub_nonneg.mpr wu
  have phu := sub_nonneg.mpr hu
  have pdu := sub_nonneg.mpr du
  have pvu := sub_nonneg.mpr vu
  linarith only [regular,
    y52,
    mul_le_mul_of_nonneg_left s26_389 scale,
    mul_nonneg phl pwu,
    mul_nonneg phu pdu,
    mul_nonneg phu pvu,
    mul_nonneg pdu pwu,
    mul_nonneg pvu pwu]

lemma cellB11 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 13/32 ≤ h) (hu : h ≤ 33/80)
    (dl : 17/80 ≤ d) (du : d ≤ 9/40)
    (vl : 3/16 ≤ h-d) (vu : h-d ≤ 1/5)
    (wl : 5/8 ≤ h+d) (wu : h+d ≤ 51/80)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have least := r.least
  have v26 := line26 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w265 := line265 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y52 := line52 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s26_265 : d+((2*(h-d)+1/8)+(2*(h+d)-5/8))/2 ≤ s := by
    linarith only [v26,w265,z]
  have phu := sub_nonneg.mpr hu
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  linarith only [regular,
    y52,
    mul_le_mul_of_nonneg_left s26_265 scale,
    least,
    s26_265,
    mul_nonneg phu pdu,
    mul_nonneg phu pvl,
    mul_nonneg phu pvu,
    mul_nonneg pvu pvu]

lemma cellB12 (e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 19/48 ≤ h) (hu : h ≤ 33/80)
    (dl : 1/6 ≤ d) (du : d ≤ 35/192)
    (vl : 11/48 ≤ h-d) (vu : h-d ≤ 59/240)
    (wl : 9/16 ≤ h+d) (wu : h+d ≤ 19/32)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v78 := line78 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have wG1 := c.central (by linarith only [wl]) (by linarith only [wu])
    (by linarith only [du])
  have y4 := line4 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s78_G1 : d+((1-2*(h-d))+(45/64))/2 ≤ s := by
    linarith only [v78,wG1,z]
  have phu := sub_nonneg.mpr hu
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pvu := sub_nonneg.mpr vu
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s78_G1 scale,
    mul_nonneg phu pdl,
    mul_nonneg phu pdu,
    mul_nonneg pdl pvu,
    mul_nonneg pdu pvu,
    mul_nonneg pvu pvu]

lemma cellB13 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 79/192 ≤ h) (hu : h ≤ 33/80)
    (dl : 29/160 ≤ d) (du : d ≤ 11/60)
    (vl : 11/48 ≤ h-d) (vu : h-d ≤ 37/160)
    (wl : 19/32 ≤ h+d) (wu : h+d ≤ 143/240)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v78 := line78 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w127 := line127 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y427 := line427 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s78_127 : d+((1-2*(h-d))+((h+d)+1/16))/2 ≤ s := by
    linarith only [v78,w127,z]
  have phu := sub_nonneg.mpr hu
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  linarith only [regular,
    y427,
    mul_le_mul_of_nonneg_left s78_127 scale,
    mul_nonneg phu pdl,
    mul_nonneg phu pdu,
    mul_nonneg phu pvl,
    mul_nonneg pdu pvu,
    mul_nonneg pvu pvu]

lemma cellB14 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (hu : h ≤ 33/80)
    (_dl : 7/24 ≤ d) (du : d ≤ 1/3)
    (vl : 1/24 ≤ h-d) (vu : h-d ≤ 29/240)
    (wl : 2/3 ≤ h+d) (wu : h+d ≤ 179/240)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have least := r.least
  have v22 := line22 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w15 := line15 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s22_15 : d+((2*(h-d)+1/8)+(2-2*(h+d)))/2 ≤ s := by
    linarith only [v22,w15,z]
  have phu := sub_nonneg.mpr hu
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pwu := sub_nonneg.mpr wu
  linarith only [least,
    s22_15,
    mul_nonneg phu pdu,
    mul_nonneg phu pvl,
    mul_nonneg phu pvu,
    mul_nonneg pvl pwu,
    mul_nonneg pvu pwu]

lemma cellB15 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 3/8 ≤ h) (hu : h ≤ 33/80)
    (dl : 1/3 ≤ d) (du : d ≤ 33/80)
    (vl : 0 ≤ h-d) (vu : h-d ≤ 19/240)
    (wl : 17/24 ≤ h+d) (wu : h+d ≤ 33/40)
    (r : Deficit h s d y (-36+960*h)) : False := by
  have least := r.least
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v25 := line25 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w3 := line3 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s25_3 : d+((4*(h-d))+(1/2))/2 ≤ s := by
    linarith only [v25,w3,z]
  have phl := sub_nonneg.mpr hl
  have pdl := sub_nonneg.mpr dl
  have pwl := sub_nonneg.mpr wl
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  linarith only [least,
    s25_3,
    gain,
    mul_le_mul_of_nonneg_left s25_3 other,
    mul_nonneg phl pdl,
    mul_nonneg phl pwl,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvl]

set_option maxHeartbeats 1400000 in
lemma blockB (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (l : 3/8 ≤ h) (u : h ≤ 33/80) (m : 1/6 ≤ d) (n : d ≤ h) (_t : h+d ≤ 1)
    (r : Deficit h s d y (-36+960*h)) : False := by
  rcases le_total (d) (7/24) with cut2|cut2
  · rcases le_total (h-d) (3/16) with cut4|cut4
    · rcases le_total (d) (11/48) with cut6|cut6
      · exact cellB1 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact cellB2 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
    · rcases le_total (h-d) (11/48) with cut6|cut6
      · rcases le_total (h+d) (19/32) with cut8|cut8
        · exact cellB3 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) r
        · rcases le_total (d) (5/24) with cut10|cut10
          · rcases le_total (h-d) (7/32) with cut12|cut12
            · rcases le_total (h-d) (5/24) with cut14|cut14
              · exact cellB4 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                  (by linarith) (by linarith) (by linarith) (by linarith) r
              · rcases le_total (h+d) (29/48) with cut16|cut16
                · exact cellB5 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith) r
                · exact cellB6 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith) r
            · rcases le_total (d) (3/16) with cut14|cut14
              · exact cellB7 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                  (by linarith) (by linarith) (by linarith) (by linarith) r
              · rcases le_total (h+d) (29/48) with cut16|cut16
                · exact cellB8 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith) r
                · exact cellB9 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith) r
          · rcases le_total (h+d) (5/8) with cut12|cut12
            · exact cellB10 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) r
            · exact cellB11 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) r
      · rcases le_total (h+d) (19/32) with cut8|cut8
        · exact cellB12 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) r
        · exact cellB13 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) r
  · rcases le_total (d) (1/3) with cut4|cut4
    · exact cellB14 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact cellB15 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.DeepFC
