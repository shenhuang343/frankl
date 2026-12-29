module

public import Frankl.SectionLines

/-!
# The lower interval of the column price
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC

variable {x y h d s a b : ℝ}

lemma cellA1 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 11/40 ≤ h) (hu : h ≤ 55/192)
    (dl : 39/160 ≤ d) (du : d ≤ 4/15)
    (vl : 1/120 ≤ h-d) (vu : h-d ≤ 1/32)
    (wl : 83/160 ≤ h+d) (wu : h+d ≤ 13/24)
    (r : Deficit h s d y (114+560*h)) : False := by
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v64 := line64 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w234 := line234 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s64_234 : d+((5*(h-d))+(2*(h+d)-15/32))/2 ≤ s := by
    linarith only [v64,w234,z]
  have phl := sub_nonneg.mpr hl
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pdl := sub_nonneg.mpr dl
  have pdu := sub_nonneg.mpr du
  have pwl := sub_nonneg.mpr wl
  linarith only [gain,
    mul_le_mul_of_nonneg_left s64_234 other,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pwl,
    mul_nonneg pvu pwl]

lemma cellA2 (e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 11/40 ≤ h) (hu : h ≤ 7/24)
    (dl : 23/120 ≤ d) (du : d ≤ 5/24)
    (vl : 1/15 ≤ h-d) (vu : h-d ≤ 1/12)
    (wl : 7/15 ≤ h+d) (wu : h+d ≤ 1/2)
    (r : Deficit h s d y (114+560*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have raised := r.raised
  unfold basic at raised
  have v25 := line25 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have wG2 := c.narrow (by linarith only [wl]) (by linarith only [wu])
    (by linarith only [du])
  have y9 := line9 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s25_G2 : d+((4*(h-d))+(2/3))/2 ≤ s := by
    linarith only [v25,wG2,z]
  have phl := sub_nonneg.mpr hl
  have phu := sub_nonneg.mpr hu
  have pdl := sub_nonneg.mpr dl
  have pvu := sub_nonneg.mpr vu
  have pvl := sub_nonneg.mpr vl
  linarith only [raised,
    y9,
    mul_le_mul_of_nonneg_left s25_G2 scale,
    mul_nonneg phl phu,
    mul_nonneg phl pdl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pvl pvl]

lemma cellA3 (e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 11/40 ≤ h) (hu : h ≤ 5/16)
    (dl : 5/24 ≤ d) (du : d ≤ 15/64)
    (vl : 13/320 ≤ h-d) (vu : h-d ≤ 1/12)
    (wl : 29/60 ≤ h+d) (wu : h+d ≤ 13/24)
    (r : Deficit h s d y (114+560*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have raised := r.raised
  unfold basic at raised
  have v56 := line56 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have wG3 := c.linear (by linarith only [wl]) (by linarith only [wu])
    (by linarith only [dl])
  have y60 := line60 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s56_G3 : d+((3*(h-d)+1/16)+(3/2-4*d))/2 ≤ s := by
    linarith only [v56,wG3,z]
  have phu := sub_nonneg.mpr hu
  have pdu := sub_nonneg.mpr du
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  linarith only [raised,
    y60,
    mul_le_mul_of_nonneg_left s56_G3 scale,
    mul_nonneg phu pdu,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pvu,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pvu]

lemma cellA4 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 11/40 ≤ h) (hu : h ≤ 107/384)
    (dl : 15/64 ≤ d) (_du : d ≤ 77/320)
    (vl : 11/320 ≤ h-d) (vu : h-d ≤ 1/24)
    (wl : 163/320 ≤ h+d) (wu : h+d ≤ 33/64)
    (r : Deficit h s d y (114+560*h)) : False := by
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v64 := line64 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w417 := line417 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s64_417 : d+((5*(h-d))+(3*(h+d)-63/64))/2 ≤ s := by
    linarith only [v64,w417,z]
  have wG3 := c.linear (by linarith only [wl]) (by linarith only [wu])
    (by linarith only [dl])
  have s64_G3 : d+((5*(h-d))+(3/2-4*d))/2 ≤ s := by
    linarith only [v64,wG3,z]
  have phl := sub_nonneg.mpr hl
  have phu := sub_nonneg.mpr hu
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pdl := sub_nonneg.mpr dl
  linarith only [gain,
    mul_le_mul_of_nonneg_left s64_417 other,
    mul_le_mul_of_nonneg_left s64_G3 other,
    mul_nonneg phl phu,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pdl]

lemma cellA5 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 53/192 ≤ h) (hu : h ≤ 9/32)
    (dl : 15/64 ≤ d) (_du : d ≤ 91/384)
    (vl : 1/24 ≤ h-d) (vu : h-d ≤ 3/64)
    (wl : 49/96 ≤ h+d) (wu : h+d ≤ 33/64)
    (r : Deficit h s d y (114+560*h)) : False := by
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v22 := line22 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w234 := line234 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s22_234 : d+((2*(h-d)+1/8)+(2*(h+d)-15/32))/2 ≤ s := by
    linarith only [v22,w234,z]
  have wG3 := c.linear (by linarith only [wl]) (by linarith only [wu])
    (by linarith only [dl])
  have s22_G3 : d+((2*(h-d)+1/8)+(3/2-4*d))/2 ≤ s := by
    linarith only [v22,wG3,z]
  have phl := sub_nonneg.mpr hl
  have pwl := sub_nonneg.mpr wl
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pwu := sub_nonneg.mpr wu
  linarith only [gain,
    mul_le_mul_of_nonneg_left s22_234 other,
    mul_le_mul_of_nonneg_left s22_G3 other,
    mul_nonneg phl pwl,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pvl pwu]

lemma cellA6 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 11/40 ≤ h) (hu : h ≤ 7/24)
    (_dl : 15/64 ≤ d) (_du : d ≤ 1/4)
    (vl : 1/32 ≤ h-d) (vu : h-d ≤ 11/192)
    (wl : 33/64 ≤ h+d) (wu : h+d ≤ 17/32)
    (r : Deficit h s d y (114+560*h)) : False := by
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v56 := line56 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w234 := line234 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s56_234 : d+((3*(h-d)+1/16)+(2*(h+d)-15/32))/2 ≤ s := by
    linarith only [v56,w234,z]
  have phl := sub_nonneg.mpr hl
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pwl := sub_nonneg.mpr wl
  have pwu := sub_nonneg.mpr wu
  linarith only [gain,
    mul_le_mul_of_nonneg_left s56_234 other,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pvl pwl,
    mul_nonneg pvu pwl,
    mul_nonneg pwl pwu]

lemma cellA7 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 7/24 ≤ h) (hu : h ≤ 19/64)
    (dl : 15/64 ≤ d) (_du : d ≤ 23/96)
    (vl : 5/96 ≤ h-d) (vu : h-d ≤ 1/16)
    (wl : 101/192 ≤ h+d) (wu : h+d ≤ 17/32)
    (r : Deficit h s d y (114+560*h)) : False := by
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v22 := line22 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w111 := line111 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s22_111 : d+((2*(h-d)+1/8)+((h+d)+1/16))/2 ≤ s := by
    linarith only [v22,w111,z]
  have phl := sub_nonneg.mpr hl
  have pvu := sub_nonneg.mpr vu
  have pdl := sub_nonneg.mpr dl
  have pvl := sub_nonneg.mpr vl
  have pwl := sub_nonneg.mpr wl
  have pwu := sub_nonneg.mpr wu
  linarith only [gain,
    mul_le_mul_of_nonneg_left s22_111 other,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pdl pvu,
    mul_nonneg pvl pwl,
    mul_nonneg pwl pwu]

lemma cellA8 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 9/32 ≤ h) (hu : h ≤ 59/192)
    (dl : 15/64 ≤ d) (_du : d ≤ 49/192)
    (vl : 1/32 ≤ h-d) (vu : h-d ≤ 7/96)
    (wl : 17/32 ≤ h+d) (wu : h+d ≤ 13/24)
    (r : Deficit h s d y (114+560*h)) : False := by
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v56 := line56 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w71 := line71 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s56_71 : d+((3*(h-d)+1/16)+(3*(h+d)-1))/2 ≤ s := by
    linarith only [v56,w71,z]
  have phl := sub_nonneg.mpr hl
  have pvl := sub_nonneg.mpr vl
  have phu := sub_nonneg.mpr hu
  have pwl := sub_nonneg.mpr wl
  have pdl := sub_nonneg.mpr dl
  have pvu := sub_nonneg.mpr vu
  linarith only [gain,
    mul_le_mul_of_nonneg_left s56_71 other,
    mul_nonneg phl pvl,
    mul_nonneg phu pwl,
    mul_nonneg pdl pvl,
    mul_nonneg pvl pwl,
    mul_nonneg pvu pwl]

lemma cellA9 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 11/40 ≤ h) (hu : h ≤ 1/3)
    (_dl : 11/48 ≤ d) (du : d ≤ 7/24)
    (vl : 0 ≤ h-d) (vu : h-d ≤ 1/12)
    (wl : 13/24 ≤ h+d) (wu : h+d ≤ 7/12)
    (r : Deficit h s d y (114+560*h)) : False := by
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v25 := line25 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w40 := line40 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s25_40 : d+((4*(h-d))+(5/8))/2 ≤ s := by
    linarith only [v25,w40,z]
  have phl := sub_nonneg.mpr hl
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pdu := sub_nonneg.mpr du
  linarith only [gain,
    mul_le_mul_of_nonneg_left s25_40 other,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvu]

lemma cellA10 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 11/40 ≤ h) (hu : h ≤ 5/16)
    (dl : 1/6 ≤ d) (du : d ≤ 11/48)
    (vl : 1/12 ≤ h-d) (vu : h-d ≤ 7/48)
    (wl : 53/120 ≤ h+d) (wu : h+d ≤ 13/24)
    (r : Deficit h s d y (114+560*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v7 := line7 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w3 := line3 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y4 := line4 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s7_3 : d+(((h-d)+1/4)+(1/2))/2 ≤ s := by
    linarith only [v7,w3,z]
  have y19 := line19 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have w4 := line4 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s7_4 : d+(((h-d)+1/4)+(1-(h+d)))/2 ≤ s := by
    linarith only [v7,w4,z]
  have phu := sub_nonneg.mpr hu
  have pvl := sub_nonneg.mpr vl
  have pdl := sub_nonneg.mpr dl
  have pvu := sub_nonneg.mpr vu
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s7_3 scale,
    y19,
    mul_le_mul_of_nonneg_left s7_4 scale,
    mul_nonneg phu pvl,
    mul_nonneg pdl pdl,
    mul_nonneg pdl pvu]

lemma cellA11 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (hl : 5/16 ≤ h) (hu : h ≤ 3/8)
    (dl : 1/6 ≤ d) (du : d ≤ 1/4)
    (vl : 1/12 ≤ h-d) (vu : h-d ≤ 5/24)
    (wl : 23/48 ≤ h+d) (wu : h+d ≤ 7/12)
    (r : Deficit h s d y (114+560*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have regular := r.regular
  unfold basic at regular
  have v7 := line7 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w1 := line1 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y4 := line4 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s7_1 : d+(((h-d)+1/4)+((h+d)))/2 ≤ s := by
    linarith only [v7,w1,z]
  have w3 := line3 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have s7_3 : d+(((h-d)+1/4)+(1/2))/2 ≤ s := by
    linarith only [v7,w3,z]
  have phl := sub_nonneg.mpr hl
  have phu := sub_nonneg.mpr hu
  have pdu := sub_nonneg.mpr du
  have pvu := sub_nonneg.mpr vu
  have pdl := sub_nonneg.mpr dl
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s7_1 scale,
    mul_le_mul_of_nonneg_left s7_3 scale,
    mul_nonneg phl phu,
    mul_nonneg phl pdu,
    mul_nonneg phl pvu,
    mul_nonneg pdl pdl]

lemma cellA12 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 7/24 ≤ h) (hu : h ≤ 3/8)
    (dl : 5/24 ≤ d) (du : d ≤ 3/8)
    (vl : 0 ≤ h-d) (vu : h-d ≤ 1/6)
    (wl : 7/12 ≤ h+d) (wu : h+d ≤ 3/4)
    (r : Deficit h s d y (114+560*h)) : False := by
  have scale : 0 ≤ 205-280*h := by linarith only [hu]
  have raised := r.raised
  unfold basic at raised
  have other : 0 ≤ 275-280*h := by linarith only [hu]
  have gain := r.gain
  have v2 := line2 e (by linarith only [vl,vu]) (by linarith only [vl,vu])
  have w21 := line21 f (by linarith only [wl,wu]) (by linarith only [wl,wu])
  have y3 := line3 g (by linarith only [dl,du]) (by linarith only [dl,du])
  have s2_21 : d+((3*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v2,w21,z]
  have phu := sub_nonneg.mpr hu
  have pvl := sub_nonneg.mpr vl
  have pvu := sub_nonneg.mpr vu
  have pwu := sub_nonneg.mpr wu
  linarith only [raised,
    y3,
    mul_le_mul_of_nonneg_left s2_21 scale,
    gain,
    mul_le_mul_of_nonneg_left s2_21 other,
    mul_nonneg phu pvl,
    mul_nonneg phu pvu,
    mul_nonneg pvl pwu,
    mul_nonneg pwu pwu]

set_option maxHeartbeats 1400000 in
lemma blockA (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (c : Guard (h+d) d b) (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (l : 11/40 ≤ h) (u : h ≤ 3/8) (m : 1/6 ≤ d) (n : d ≤ h) (_t : h+d ≤ 1)
    (r : Deficit h s d y (114+560*h)) : False := by
  rcases le_total (h+d) (7/12) with cut2|cut2
  · rcases le_total (h-d) (1/12) with cut4|cut4
    · rcases le_total (h+d) (13/24) with cut6|cut6
      · rcases le_total (h-d) (1/32) with cut8|cut8
        · exact cellA1 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) r
        · rcases le_total (d) (5/24) with cut10|cut10
          · exact cellA2 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) r
          · rcases le_total (d) (15/64) with cut12|cut12
            · exact cellA3 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) r
            · rcases le_total (h+d) (17/32) with cut14|cut14
              · rcases le_total (h) (7/24) with cut16|cut16
                · rcases le_total (h+d) (33/64) with cut18|cut18
                  · rcases le_total (h-d) (1/24) with cut20|cut20
                    · exact cellA4 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                        (by linarith) (by linarith) (by linarith) (by linarith) r
                    · exact cellA5 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                        (by linarith) (by linarith) (by linarith) (by linarith) r
                  · exact cellA6 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                      (by linarith) (by linarith) (by linarith) (by linarith) r
                · exact cellA7 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith) r
              · exact cellA8 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
                  (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact cellA9 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
    · rcases le_total (h) (5/16) with cut6|cut6
      · exact cellA10 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact cellA11 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
  · exact cellA12 e f c g z (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.DeepFC
