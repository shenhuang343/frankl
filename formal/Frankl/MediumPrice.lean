module

public import Frankl.SmallPrice

/-!
# The middle interval of the column price
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights EdgeStability DenseFC FinerFC

variable {x y h d s a b : ℝ}

lemma cellB1 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 7/24 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 5/6)
    (r : Short h s d y (72*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have raised := r.raised
  unfold core at raised
  have least := r.least
  have v25 := line25 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w3 := line3 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y35 := line35 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s25_3 : d+((4*(h-d))+(1/2))/2 ≤ s := by
    linarith only [v25,w3,z]
  have phl := sub_nonneg.mpr _hl
  have pwl := sub_nonneg.mpr _wl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pwu := sub_nonneg.mpr _wu
  linarith only [raised,
    y35,
    mul_le_mul_of_nonneg_left s25_3 scale,
    least,
    s25_3,
    mul_nonneg phl phl,
    mul_nonneg phl pwl,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pwu]

lemma cellB2 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 1/6 ≤ d) (_du : d ≤ 3/16)
    (_vl : 3/16 ≤ h-d) (_vu : h-d ≤ 1/4)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 29/48)
    (r : Short h s d y (72*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have regular := r.regular
  unfold core at regular
  have v3 := line3 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w197 := line197 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y4 := line4 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s3_197 : d+((1/2)+((h+d)+1/16))/2 ≤ s := by
    linarith only [v3,w197,z]
  have phu := sub_nonneg.mpr _hu
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [regular,
    y4,
    mul_le_mul_of_nonneg_left s3_197 scale,
    mul_nonneg phu pvl,
    mul_nonneg phu pvu,
    mul_nonneg pvu pvu,
    mul_nonneg pvu pwu]

lemma cellB3 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 3/16 ≤ d) (_du : d ≤ 7/32)
    (_vl : 5/32 ≤ h-d) (_vu : h-d ≤ 11/48)
    (_wl : 9/16 ≤ h+d) (_wu : h+d ≤ 61/96)
    (r : Short h s d y (72*h)) : False := by
  have scale : 0 ≤ 17-24*h := by linarith only [_hu]
  have regular := r.regular
  unfold core at regular
  have v48 := line48 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w40 := line40 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y19 := line19 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s48_40 : d+(((h-d)+5/16)+(5/8))/2 ≤ s := by
    linarith only [v48,w40,z]
  have phu := sub_nonneg.mpr _hu
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [regular,
    y19,
    mul_le_mul_of_nonneg_left s48_40 scale,
    mul_nonneg phu pvl,
    mul_nonneg phu pvu,
    mul_nonneg phu pwu,
    mul_nonneg pvu pvu,
    mul_nonneg pvu pwu]

lemma cellB4 (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (_g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 5/12)
    (_dl : 7/32 ≤ d) (_du : d ≤ 1/3)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 19/96)
    (_wl : 19/32 ≤ h+d) (_wu : h+d ≤ 3/4)
    (r : Short h s d y (72*h)) : False := by
  have least := r.least
  have v38 := line38 e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w21 := line21 f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s38_21 : d+((2*(h-d)+1/8)+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v38,w21,z]
  have phu := sub_nonneg.mpr _hu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [least,
    s38_21,
    mul_nonneg phu pdu,
    mul_nonneg phu pvl,
    mul_nonneg phu pvu,
    mul_nonneg pdu pwu,
    mul_nonneg pvu pvu]

lemma blockB (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (g : Admissible (2*d) y) (z : s = d+(a+b)/2)
    (l : 3/8 ≤ h) (u : h ≤ 5/12) (m : 1/6 ≤ d) (n : d ≤ h) (_t : h+d ≤ 1)
    (r : Short h s d y (72*h)) : False := by
  rcases le_total (h-d) (1/12) with cut2|cut2
  · exact cellB1 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) r
  · rcases le_total (d) (7/32) with cut4|cut4
    · rcases le_total (d) (3/16) with cut6|cut6
      · exact cellB2 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact cellB3 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact cellB4 e f g z (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.SharpFC
