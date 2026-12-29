module

public import Frankl.ProfileLines

/-!
# The lower interval of the column price
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights EdgeStability DenseFC FinerFC

variable {x y h d s a b : ℝ}

lemma cellA1 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/18 ≤ h) (_hu : h ≤ 59/192)
    (_dl : 71/288 ≤ d) (_du : d ≤ 7/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 151/288 ≤ h+d) (_wu : h+d ≤ 7/12)
    (r : Short h s d y (9+48*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have raised := r.raised
  unfold core at raised
  have v64 := line64 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w111 := line111 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y1 := line1 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s64_111 : d+((5*(h-d))+((h+d)+1/16))/2 ≤ s := by
    linarith only [v64,w111,z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  have pwl := sub_nonneg.mpr _wl
  linarith only [raised,
    y1,
    mul_le_mul_of_nonneg_left s64_111 scale,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg phl pwu,
    mul_nonneg pvl pvl,
    mul_nonneg pvu pwl]

lemma cellA2 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/18 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 7/36 ≤ d) (_du : d ≤ 11/48)
    (_vl : 7/144 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 17/36 ≤ h+d) (_wu : h+d ≤ 25/48)
    (r : Short h s d y (9+48*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have raised := r.raised
  unfold core at raised
  have v22 := line22 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w3 := line3 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y19 := line19 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s22_3 : d+((2*(h-d)+1/8)+(1/2))/2 ≤ s := by
    linarith only [v22,w3,z]
  have w4 := line4 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s22_4 : d+((2*(h-d)+1/8)+(1-(h+d)))/2 ≤ s := by
    linarith only [v22,w4,z]
  have phl := sub_nonneg.mpr _hl
  have phu := sub_nonneg.mpr _hu
  have pvu := sub_nonneg.mpr _vu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  linarith only [raised,
    y19,
    mul_le_mul_of_nonneg_left s22_3 scale,
    mul_le_mul_of_nonneg_left s22_4 scale,
    mul_nonneg phl phu,
    mul_nonneg phl pvu,
    mul_nonneg pdu pdu,
    mul_nonneg pdu pvl]

lemma cellA3 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/18 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 11/48 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/32 ≤ h-d) (_vu : h-d ≤ 1/16)
    (_wl : 73/144 ≤ h+d) (_wu : h+d ≤ 13/24)
    (r : Short h s d y (9+48*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have raised := r.raised
  unfold core at raised
  have v56 := line56 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w71 := line71 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y31 := line31 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s56_71 : d+((3*(h-d)+1/16)+(3*(h+d)-1))/2 ≤ s := by
    linarith only [v56,w71,z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  have pdl := sub_nonneg.mpr _dl
  linarith only [raised,
    y31,
    mul_le_mul_of_nonneg_left s56_71 scale,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg phl pwu,
    mul_nonneg pdl pvl,
    mul_nonneg pvl pvl]

lemma cellA4 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 9/32 ≤ h) (_hu : h ≤ 7/24)
    (_dl : 1/4 ≤ d) (_du : d ≤ 25/96)
    (_vl : 1/32 ≤ h-d) (_vu : h-d ≤ 1/24)
    (_wl : 17/32 ≤ h+d) (_wu : h+d ≤ 53/96)
    (r : Short h s d y (9+48*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have raised := r.raised
  unfold core at raised
  have v64 := line64 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w267 := line267 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y266 := line266 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s64_267 : d+((5*(h-d))+(2*(h+d)-15/32))/2 ≤ s := by
    linarith only [v64,w267,z]
  have phl := sub_nonneg.mpr _hl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pwl := sub_nonneg.mpr _wl
  linarith only [raised,
    y266,
    mul_le_mul_of_nonneg_left s64_267 scale,
    mul_nonneg phl pvu,
    mul_nonneg pdl pdu,
    mul_nonneg pdl pvl,
    mul_nonneg pvl pvl,
    mul_nonneg pvu pwl]

lemma cellA5 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 1/3)
    (_dl : 5/24 ≤ d) (_du : d ≤ 53/192)
    (_vl : 1/32 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 7/12)
    (r : Short h s d y (9+48*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have raised := r.raised
  unfold core at raised
  have v56 := line56 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w102 := line102 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y4 := line4 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s56_102 : d+((3*(h-d)+1/16)+(2*(h+d)-1/2))/2 ≤ s := by
    linarith only [v56,w102,z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  have pwl := sub_nonneg.mpr _wl
  linarith only [raised,
    y4,
    mul_le_mul_of_nonneg_left s56_102 scale,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg phl pwu,
    mul_nonneg pvl pvl,
    mul_nonneg pvu pwl]

lemma cellA6 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/4 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 3/4)
    (r : Short h s d y (9+48*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have raised := r.raised
  unfold core at raised
  have v25 := line25 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w21 := line21 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y3 := line3 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s25_21 : d+((4*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v25,w21,z]
  have phl := sub_nonneg.mpr _hl
  have pwl := sub_nonneg.mpr _wl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [raised,
    y3,
    mul_le_mul_of_nonneg_left s25_21 scale,
    mul_nonneg phl pwl,
    mul_nonneg pdu pdu,
    mul_nonneg pvl pvu,
    mul_nonneg pvl pwu,
    mul_nonneg pwl pwl]

lemma cellA7 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/18 ≤ h) (_hu : h ≤ 3/8)
    (_dl : 1/6 ≤ d) (_du : d ≤ 7/24)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 5/24)
    (_wl : 4/9 ≤ h+d) (_wu : h+d ≤ 2/3)
    (r : Short h s d y (9+48*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have regular := r.regular
  unfold core at regular
  have v7 := line7 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w1 := line1 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y4 := line4 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s7_1 : d+(((h-d)+1/4)+((h+d)))/2 ≤ s := by
    linarith only [v7,w1,z]
  have w3 := line3 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s7_3 : d+(((h-d)+1/4)+(1/2))/2 ≤ s := by
    linarith only [v7,w3,z]
  have phl := sub_nonneg.mpr _hl
  have phu := sub_nonneg.mpr _hu
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s7_1 scale,
    mul_le_mul_of_nonneg_left s7_3 scale,
    mul_nonneg phl phu,
    mul_nonneg pdl pdl,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvl]

lemma blockA (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (l : 5/18 ≤ h) (u : h ≤ 3/8) (m : 1/6 ≤ d) (n : d ≤ h) (_t : h+d ≤ 1)
    (r : Short h s d y (9+48*h)) : False := by
  rcases le_total (h-d) (1/12) with cut2|cut2
  · rcases le_total (h+d) (7/12) with cut4|cut4
    · rcases le_total (h-d) (1/32) with cut6|cut6
      · exact cellA1 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
      · rcases le_total (h) (7/24) with cut8|cut8
        · rcases le_total (d) (11/48) with cut10|cut10
          · exact cellA2 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) r
          · rcases le_total (d) (1/4) with cut12|cut12
            · exact cellA3 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) r
            · exact cellA4 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) r
        · exact cellA5 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact cellA6 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) r
  · exact cellA7 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.SharpFC
