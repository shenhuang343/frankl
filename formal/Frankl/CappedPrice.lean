module

public import Frankl.MediumPrice

/-!
# The upper interval of the column price
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights EdgeStability DenseFC FinerFC

variable {x y h d s a b : ℝ}

lemma cellC1 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/6 ≤ d) (_du : d ≤ 5/24)
    (_vl : 5/24 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 31/48)
    (r : Short h s d y (30)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have regular := r.regular
  unfold core at regular
  have v117 := line117 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w21 := line21 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y4 := line4 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s117_21 : d+((3/4-(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v117,w21,z]
  have y9 := line9 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have phl := sub_nonneg.mpr _hl
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pwu := sub_nonneg.mpr _wu
  have pvl := sub_nonneg.mpr _vl
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s117_21 scale,
    y9,
    mul_nonneg phl pdl,
    mul_nonneg phl pdu,
    mul_nonneg phl pwu,
    mul_nonneg pvl pvl]

lemma cellC2 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 1/6 ≤ d) (_du : d ≤ 3/16)
    (_vl : 1/4 ≤ h-d) (_vu : h-d ≤ 13/48)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 5/8)
    (r : Short h s d y (30)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have regular := r.regular
  unfold core at regular
  have v79 := line79 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w21 := line21 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y4 := line4 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s79_21 : d+((4*(h-d)-1/2)+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v79,w21,z]
  have phl := sub_nonneg.mpr _hl
  have pwl := sub_nonneg.mpr _wl
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s79_21 scale,
    mul_nonneg phl pwl,
    mul_nonneg pdl pdu,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvu]

lemma cellC3 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 5/24 ≤ d) (_du : d ≤ 1/4)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 11/48)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 11/16)
    (r : Short h s d y (30)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have regular := r.regular
  unfold core at regular
  have least := r.least
  have v48 := line48 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w40 := line40 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y52 := line52 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s48_40 : d+(((h-d)+5/16)+(5/8))/2 ≤ s := by
    linarith only [v48,w40,z]
  have phl := sub_nonneg.mpr _hl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  linarith only [regular,
    y52,
    mul_le_mul_of_nonneg_left s48_40 scale,
    least,
    s48_40,
    mul_nonneg phl pdu,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pdl]

lemma cellC4 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/6 ≤ d) (_du : d ≤ 1/4)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/2)
    (_wl : 29/48 ≤ h+d) (_wu : h+d ≤ 11/12)
    (r : Short h s d y (30)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have regular := r.regular
  unfold core at regular
  have least := r.least
  have v3 := line3 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w35 := line35 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y4 := line4 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s3_35 : d+((1/2)+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v3,w35,z]
  have phl := sub_nonneg.mpr _hl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s3_35 scale,
    least,
    s3_35,
    mul_nonneg phl pvu,
    mul_nonneg phl pwu,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvl]

lemma cellC5 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 11/24)
    (_dl : 1/3 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 5/6)
    (r : Short h s d y (30)) : False := by
  have least := r.least
  have v25 := line25 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w3 := line3 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s25_3 : d+((4*(h-d))+(1/2))/2 ≤ s := by
    linarith only [v25,w3,z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  linarith only [least,
    s25_3,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvu,
    mul_nonneg pvl pvl]

lemma cellC6 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 13/24)
    (_dl : 3/8 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 1)
    (r : Short h s d y (30)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have raised := r.raised
  unfold core at raised
  have least := r.least
  have v25 := line25 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w10 := line10 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y15 := line15 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s25_10 : d+((4*(h-d))+(3-3*(h+d)))/2 ≤ s := by
    linarith only [v25,w10,z]
  have pdl := sub_nonneg.mpr _dl
  have pvl := sub_nonneg.mpr _vl
  have pdu := sub_nonneg.mpr _du
  have pvu := sub_nonneg.mpr _vu
  linarith only [raised,
    y15,
    mul_le_mul_of_nonneg_left s25_10 scale,
    least,
    s25_10,
    mul_nonneg pdl pvl,
    mul_pos (sub_pos.mpr r.proper) (sub_pos.mpr r.proper),
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvu]

lemma cellC7 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/4 ≤ d) (_du : d ≤ 11/24)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 5/12)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 1)
    (r : Short h s d y (30)) : False := by
  have least := r.least
  have v13 := line13 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w15 := line15 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s13_15 : d+(((h-d)+1/4)+(2-2*(h+d)))/2 ≤ s := by
    linarith only [v13,w15,z]
  have phl := sub_nonneg.mpr _hl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  linarith only [least,
    s13_15,
    mul_nonneg phl pdu,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pdl,
    mul_nonneg pvl pvl]

lemma blockC (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (l : 5/12 ≤ h) (u : h ≤ 2/3) (m : 1/6 ≤ d) (n : d ≤ h) (t : h+d ≤ 1)
    (r : Short h s d y (30)) : False := by
  rcases le_total (d) (1/4) with cut2|cut2
  · rcases le_total (h) (7/16) with cut4|cut4
    · rcases le_total (d) (5/24) with cut6|cut6
      · rcases le_total (h-d) (1/4) with cut8|cut8
        · exact cellC1 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) r
        · exact cellC2 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact cellC3 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact cellC4 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) r
  · rcases le_total (h-d) (1/12) with cut4|cut4
    · rcases le_total (h+d) (5/6) with cut6|cut6
      · exact cellC5 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact cellC6 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact cellC7 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.SharpFC
