module

public import Frankl.MiddleRegion

/-!
# The upper interval of the column price
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC

variable {x y h d s a b : ℝ}

lemma cellC1 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (_hu : h ≤ 11/24)
    (dl : 79/240 ≤ d) (_du : d ≤ 5/12)
    (vl : 0 ≤ h-d) (vu : h-d ≤ 1/12)
    (wl : 89/120 ≤ h+d) (wu : h+d ≤ 5/6)
    (r : Deficit h s d y (360)) : False := by
  have least := r.least
  have v25 := line25 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w3 := line3 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s25_3 : d+((4*(h-d))+(1/2))/2 ≤ s := by
    linarith only [v25,w3,z]
  have phl := sub_nonneg.mpr hl
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pdl := sub_nonneg.mpr dl
  linarith only [least,
    s25_3,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvu,
    mul_nonneg pvl pvl]

lemma cellC2 (e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (hu : h ≤ 27/64)
    (dl : 1/6 ≤ d) (du : d ≤ 29/160)
    (vl : 37/160 ≤ h-d) (vu : h-d ≤ 1/4)
    (wl : 139/240 ≤ h+d) (wu : h+d ≤ 19/32)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v78 := line78 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have wG1 := c.central (by linarith only [wl]) (by linarith only [wu])
    (by linarith only [du])
  have y4 := line4 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s78_G1 : d+((1-2*(h-d))+(45/64))/2 ≤ s := by
    linarith only [v78,wG1,z]
  have phl := sub_nonneg.mpr hl
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pvu := sub_nonneg.mpr vu
  have pvl := sub_nonneg.mpr vl
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s78_G1 scale,
    mul_nonneg phl pdl,
    mul_nonneg phl pdu,
    mul_nonneg phl pvu,
    mul_nonneg pdl pdl,
    mul_nonneg pdl pvl]

lemma cellC3 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (hu : h ≤ 41/96)
    (dl : 49/240 ≤ d) (du : d ≤ 7/32)
    (vl : 31/160 ≤ h-d) (vu : h-d ≤ 5/24)
    (wl : 37/60 ≤ h+d) (wu : h+d ≤ 31/48)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v244 := line244 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w1 := line1 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y69 := line69 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s244_1 : d+(((h-d)+21/64)+((h+d)))/2 ≤ s := by
    linarith only [v244,w1,z]
  have w40 := line40 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s244_40 : d+(((h-d)+21/64)+(5/8))/2 ≤ s := by
    linarith only [v244,w40,z]
  have phl := sub_nonneg.mpr hl
  have phu := sub_nonneg.mpr hu
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  linarith only [regular,
    y69,
    mul_le_mul_of_nonneg_left s244_1 scale,
    mul_le_mul_of_nonneg_left s244_40 scale,
    mul_nonneg phl phu,
    mul_nonneg phl pdl,
    mul_nonneg phl pdu,
    mul_nonneg pvl pvl]

lemma cellC4 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (_hu : h ≤ 7/16)
    (dl : 7/32 ≤ d) (_du : d ≤ 11/48)
    (vl : 11/60 ≤ h-d) (vu : h-d ≤ 5/24)
    (wl : 101/160 ≤ h+d) (wu : h+d ≤ 2/3)
    (r : Deficit h s d y (360)) : False := by
  have least := r.least
  have v26 := line26 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w1 := line1 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s26_1 : d+((2*(h-d)+1/8)+((h+d)))/2 ≤ s := by
    linarith only [v26,w1,z]
  have phl := sub_nonneg.mpr hl
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pdl := sub_nonneg.mpr dl
  have pwl := sub_nonneg.mpr wl
  linarith only [least,
    s26_1,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pvu pwl]

lemma cellC5 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (hu : h ≤ 27/64)
    (dl : 31/160 ≤ d) (du : d ≤ 5/24)
    (vl : 5/24 ≤ h-d) (vu : h-d ≤ 7/32)
    (wl : 97/160 ≤ h+d) (wu : h+d ≤ 5/8)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v117 := line117 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w389 := line389 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y120 := line120 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s117_389 : d+((3/4-(h-d))+(15/8-2*(h+d)))/2 ≤ s := by
    linarith only [v117,w389,z]
  have phl := sub_nonneg.mpr hl
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pvu := sub_nonneg.mpr vu
  have pvl := sub_nonneg.mpr vl
  have pwl := sub_nonneg.mpr wl
  linarith only [regular,
    y120,
    mul_le_mul_of_nonneg_left s117_389 scale,
    mul_nonneg phl pdl,
    mul_nonneg phl pdu,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pwl]

lemma cellC6 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (hu : h ≤ 5/12)
    (dl : 11/60 ≤ d) (du : d ≤ 3/16)
    (vl : 9/40 ≤ h-d) (vu : h-d ≤ 11/48)
    (wl : 143/240 ≤ h+d) (wu : h+d ≤ 29/48)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v366 := line366 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w127 := line127 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y86 := line86 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s366_127 : d+((49/64-(h-d))+((h+d)+1/16))/2 ≤ s := by
    linarith only [v366,w127,z]
  have phl := sub_nonneg.mpr hl
  have phu := sub_nonneg.mpr hu
  have pdl := sub_nonneg.mpr dl
  have pvl := sub_nonneg.mpr vl
  have pwl := sub_nonneg.mpr wl
  linarith only [regular,
    y86,
    mul_le_mul_of_nonneg_left s366_127 scale,
    mul_nonneg phl phu,
    mul_nonneg phl pdl,
    mul_nonneg pdl pvl,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pwl]

lemma cellC7 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (hu : h ≤ 5/12)
    (dl : 3/16 ≤ d) (du : d ≤ 19/96)
    (vl : 7/32 ≤ h-d) (vu : h-d ≤ 11/48)
    (wl : 3/5 ≤ h+d) (wu : h+d ≤ 59/96)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v48 := line48 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w497 := line497 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y254 := line254 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s48_497 : d+(((h-d)+5/16)+(81/64-(h+d)))/2 ≤ s := by
    linarith only [v48,w497,z]
  have phl := sub_nonneg.mpr hl
  have pdu := sub_nonneg.mpr du
  have pwu := sub_nonneg.mpr wu
  have pdl := sub_nonneg.mpr dl
  have pvl := sub_nonneg.mpr vl
  have pwl := sub_nonneg.mpr wl
  linarith only [regular,
    y254,
    mul_le_mul_of_nonneg_left s48_497 scale,
    mul_nonneg phl pdu,
    mul_nonneg phl pwu,
    mul_nonneg pdl pdl,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pwl]

lemma cellC8 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 5/12 ≤ h) (hu : h ≤ 41/96)
    (dl : 3/16 ≤ d) (du : d ≤ 13/64)
    (vl : 7/32 ≤ h-d) (vu : h-d ≤ 11/48)
    (wl : 29/48 ≤ h+d) (wu : h+d ≤ 5/8)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v48 := line48 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w389 := line389 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y9 := line9 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s48_389 : d+(((h-d)+5/16)+(15/8-2*(h+d)))/2 ≤ s := by
    linarith only [v48,w389,z]
  have phl := sub_nonneg.mpr hl
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pwu := sub_nonneg.mpr wu
  have pvl := sub_nonneg.mpr vl
  linarith only [regular,
    y9,
    mul_le_mul_of_nonneg_left s48_389 scale,
    mul_nonneg phl pdl,
    mul_nonneg phl pdu,
    mul_nonneg phl pwu,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pvl]

lemma cellC9 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 5/12 ≤ h) (hu : h ≤ 43/96)
    (dl : 19/96 ≤ d) (du : d ≤ 11/48)
    (vl : 5/24 ≤ h-d) (vu : h-d ≤ 11/48)
    (wl : 5/8 ≤ h+d) (wu : h+d ≤ 2/3)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v117 := line117 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w1 := line1 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y96 := line96 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s117_1 : d+((3/4-(h-d))+((h+d)))/2 ≤ s := by
    linarith only [v117,w1,z]
  have phl := sub_nonneg.mpr hl
  have pdu := sub_nonneg.mpr du
  have pwu := sub_nonneg.mpr wu
  have pdl := sub_nonneg.mpr dl
  have pvl := sub_nonneg.mpr vl
  have pwl := sub_nonneg.mpr wl
  linarith only [regular,
    y96,
    mul_le_mul_of_nonneg_left s117_1 scale,
    mul_nonneg phl pdu,
    mul_nonneg phl pwu,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pwl,
    mul_nonneg pdu pwl]

lemma cellC10 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (hu : h ≤ 5/12)
    (dl : 17/96 ≤ d) (du : d ≤ 3/16)
    (vl : 11/48 ≤ h-d) (vu : h-d ≤ 23/96)
    (wl : 19/32 ≤ h+d) (wu : h+d ≤ 29/48)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v78 := line78 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w127 := line127 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y155 := line155 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s78_127 : d+((1-2*(h-d))+((h+d)+1/16))/2 ≤ s := by
    linarith only [v78,w127,z]
  have phl := sub_nonneg.mpr hl
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pdl := sub_nonneg.mpr dl
  have pwl := sub_nonneg.mpr wl
  linarith only [regular,
    y155,
    mul_le_mul_of_nonneg_left s78_127 scale,
    mul_nonneg phl pdu,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pwl,
    mul_nonneg pdu pwl]

lemma cellC11 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 5/12 ≤ h) (hu : h ≤ 7/16)
    (dl : 11/64 ≤ d) (du : d ≤ 3/16)
    (vl : 11/48 ≤ h-d) (vu : h-d ≤ 1/4)
    (wl : 19/32 ≤ h+d) (wu : h+d ≤ 5/8)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v78 := line78 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w21 := line21 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y4 := line4 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s78_21 : d+((1-2*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v78,w21,z]
  have phl := sub_nonneg.mpr hl
  have pdl := sub_nonneg.mpr dl
  have pvl := sub_nonneg.mpr vl
  have pwu := sub_nonneg.mpr wu
  have pvu := sub_nonneg.mpr vu
  have pwl := sub_nonneg.mpr wl
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s78_21 scale,
    mul_nonneg phl pdl,
    mul_nonneg phl pvl,
    mul_nonneg phl pwu,
    mul_nonneg pvu pwl,
    mul_nonneg pwl pwu]

lemma cellC12 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (hu : h ≤ 11/24)
    (dl : 3/16 ≤ d) (du : d ≤ 7/32)
    (vl : 11/48 ≤ h-d) (vu : h-d ≤ 1/4)
    (wl : 29/48 ≤ h+d) (wu : h+d ≤ 2/3)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v78 := line78 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w21 := line21 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y19 := line19 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s78_21 : d+((1-2*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v78,w21,z]
  have pdl := sub_nonneg.mpr dl
  have pvu := sub_nonneg.mpr vu
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pwl := sub_nonneg.mpr wl
  linarith only [regular,
    y19,
    mul_le_mul_of_nonneg_left s78_21 scale,
    mul_nonneg pdl pvu,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pwl,
    mul_nonneg pvu pwl,
    mul_nonneg pwl pwl]

lemma cellC13 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (_hu : h ≤ 7/16)
    (dl : 11/48 ≤ d) (_du : d ≤ 61/240)
    (vl : 19/120 ≤ h-d) (vu : h-d ≤ 5/24)
    (wl : 77/120 ≤ h+d) (wu : h+d ≤ 2/3)
    (r : Deficit h s d y (360)) : False := by
  have least := r.least
  have v48 := line48 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w125 := line125 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s48_125 : d+(((h-d)+5/16)+(21/32))/2 ≤ s := by
    linarith only [v48,w125,z]
  have phl := sub_nonneg.mpr hl
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pdl := sub_nonneg.mpr dl
  linarith only [least,
    s48_125,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pvu]

lemma cellC14 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 33/80 ≤ h) (_hu : h ≤ 13/24)
    (dl : 5/24 ≤ d) (_du : d ≤ 3/8)
    (vl : 1/12 ≤ h-d) (vu : h-d ≤ 1/4)
    (wl : 2/3 ≤ h+d) (wu : h+d ≤ 5/6)
    (r : Deficit h s d y (360)) : False := by
  have least := r.least
  have v7 := line7 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w15 := line15 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s7_15 : d+(((h-d)+1/4)+(2-2*(h+d)))/2 ≤ s := by
    linarith only [v7,w15,z]
  have phl := sub_nonneg.mpr hl
  have pvl := sub_nonneg.mpr vl
  have pwu := sub_nonneg.mpr wu
  have pdl := sub_nonneg.mpr dl
  have pwl := sub_nonneg.mpr wl
  have pvu := sub_nonneg.mpr vu
  linarith only [least,
    s7_15,
    mul_nonneg phl pvl,
    mul_nonneg phl pwu,
    mul_nonneg pdl pwl,
    mul_nonneg pvl pvl,
    mul_nonneg pvu pwl]

lemma cellC15 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (hu : h ≤ 2/3)
    (dl : 1/6 ≤ d) (du : d ≤ 7/24)
    (vl : 1/4 ≤ h-d) (vu : h-d ≤ 1/2)
    (wl : 7/12 ≤ h+d) (wu : h+d ≤ 5/6)
    (r : Deficit h s d y (360)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v3 := line3 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w35 := line35 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y4 := line4 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s3_35 : d+((1/2)+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v3,w35,z]
  have pdl := sub_nonneg.mpr dl
  have pvl := sub_nonneg.mpr vl
  have pdu := sub_nonneg.mpr du
  have pwl := sub_nonneg.mpr wl
  have pvu := sub_nonneg.mpr vu
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s3_35 scale,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pwl,
    mul_nonneg pvl pvu,
    mul_nonneg pvu pwl]

lemma cellC16 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (hu : h ≤ 2/3)
    (_dl : 1/4 ≤ d) (du : d ≤ 1/2)
    (vl : 0 ≤ h-d) (vu : h-d ≤ 1/3)
    (wl : 5/6 ≤ h+d) (wu : h+d ≤ 1)
    (r : Deficit h s d y (360)) : False := by
  have least := r.least
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v6 := line6 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w10 := line10 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s6_10 : d+((2*(h-d))+(3-3*(h+d)))/2 ≤ s := by
    linarith only [v6,w10,z]
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pwu := sub_nonneg.mpr wu
  have pvu := sub_nonneg.mpr vu
  linarith only [least,
    s6_10,
    gain,
    mul_le_mul_of_nonneg_left s6_10 other,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pwu,
    mul_nonneg pvl pvu,
    mul_pos (sub_pos.mpr r.proper) (sub_pos.mpr r.proper)]

lemma cellC17 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 7/12 ≤ h) (hu : h ≤ 2/3)
    (dl : 1/6 ≤ d) (du : d ≤ 1/3)
    (vl : 1/3 ≤ h-d) (vu : h-d ≤ 1/2)
    (wl : 5/6 ≤ h+d) (wu : h+d ≤ 1)
    (r : Deficit h s d y (360)) : False := by
  have least := r.least
  have v4 := line4 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w10 := line10 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s4_10 : d+((1-(h-d))+(3-3*(h+d)))/2 ≤ s := by
    linarith only [v4,w10,z]
  have phu := sub_nonneg.mpr hu
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pvu := sub_nonneg.mpr vu
  linarith only [least,
    s4_10,
    mul_nonneg phu pdl,
    mul_nonneg phu pdu,
    mul_nonneg pdl pvu,
    mul_nonneg pdu pdu]

set_option maxHeartbeats 1400000 in
lemma blockC (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (l : 33/80 ≤ h) (u : h ≤ 2/3) (m : 1/6 ≤ d) (n : d ≤ h) (t : h+d ≤ 1)
    (r : Deficit h s d y (360)) : False := by
  rcases le_total (h+d) (5/6) with cut2|cut2
  · rcases le_total (h-d) (1/4) with cut4|cut4
    · rcases le_total (h-d) (1/12) with cut6|cut6
      · exact cellC1 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
      · rcases le_total (h+d) (2/3) with cut8|cut8
        · rcases le_total (d) (11/48) with cut10|cut10
          · rcases le_total (h+d) (19/32) with cut12|cut12
            · exact cellC2 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) r
            · rcases le_total (h-d) (11/48) with cut14|cut14
              · rcases le_total (h-d) (5/24) with cut16|cut16
                · rcases le_total (d) (7/32) with cut18|cut18
                  · exact cellC3 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                      (by linarith) (by linarith) (by linarith) (by linarith) r
                  · exact cellC4 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                      (by linarith) (by linarith) (by linarith) (by linarith) r
                · rcases le_total (h+d) (5/8) with cut18|cut18
                  · rcases le_total (h-d) (7/32) with cut20|cut20
                    · exact cellC5 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                        (by linarith) (by linarith) (by linarith) (by linarith) r
                    · rcases le_total (d) (3/16) with cut22|cut22
                      · exact cellC6 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                          (by linarith) (by linarith) (by linarith) (by linarith) r
                      · rcases le_total (h) (5/12) with cut24|cut24
                        · exact cellC7 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                            (by linarith) (by linarith) (by linarith) (by linarith) r
                        · exact cellC8 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                            (by linarith) (by linarith) (by linarith) (by linarith) r
                  · exact cellC9 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                      (by linarith) (by linarith) (by linarith) (by linarith) r
              · rcases le_total (d) (3/16) with cut16|cut16
                · rcases le_total (h) (5/12) with cut18|cut18
                  · exact cellC10 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                      (by linarith) (by linarith) (by linarith) (by linarith) r
                  · exact cellC11 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                      (by linarith) (by linarith) (by linarith) (by linarith) r
                · exact cellC12 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith) r
          · exact cellC13 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) r
        · exact cellC14 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact cellC15 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) r
  · rcases le_total (h-d) (1/3) with cut4|cut4
    · exact cellC16 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact cellC17 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.DeepFC
