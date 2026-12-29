module

public import Frankl.TripleLines

/-!
# One large direction above the cap
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {x y h d s t a b : ℝ}

lemma proofD1 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 67/148 ≤ h) (_hu : h ≤ 17/30)
    (_dl : 1/10 ≤ d) (_du : d ≤ 95/444)
    (_vl : 53/222 ≤ h-d) (_vu : h-d ≤ 7/15)
    (_wl : 409/740 ≤ h+d) (_wu : h+d ≤ 2/3)
    (r : SingleLoss h s t d (67/148)) : False := by
  have pushB := r.single
  simp only [margin,gap,offset,limit] at pushB
  have scaleBV : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v3 := line3 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w1 := line1 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y3 := line3 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s3_1 : d+((1/2)+((h+d)))/2 ≤ s := by
    linarith only [v3,w1,_z]
  have w40 := line40 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s3_40 : d+((1/2)+(5/8))/2 ≤ s := by
    linarith only [v3,w40,_z]
  have phl := sub_nonneg.mpr _hl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  linarith only [pushB,
    y3,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s3_1 scaleBV,
    mul_le_mul_of_nonneg_left s3_40 scaleBV,
    mul_nonneg phl pvu,
    mul_nonneg phl pwu,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pwu]

lemma proofD2 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 67/148 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/10 ≤ d) (_du : d ≤ 9/32)
    (_vl : 203/1184 ≤ h-d) (_vu : h-d ≤ 17/30)
    (_wl : 2/3 ≤ h+d) (_wu : h+d ≤ 91/96)
    (r : SingleLoss h s t d (67/148)) : False := by
  have pushfloor := r.floor
  simp only [baseline,offset,limit] at pushfloor
  have pushB := r.single
  simp only [margin,gap,offset,limit] at pushB
  have scaleBW : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have pushE := r.tilted
  simp only [margin,tilt,gap,offset,limit] at pushE
  have scaleEW : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)-((67/148)-3*(39/148)/2-(h-d)/6)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v3 := line3 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w15 := line15 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s3_15 : d+((1/2)+(2-2*(h+d)))/2 ≤ s := by
    linarith only [v3,w15,_z]
  have phu := sub_nonneg.mpr _hu
  have pdu := sub_nonneg.mpr _du
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushfloor,
    s3_15,
    pushB,
    _mom.improved,
    mul_le_mul_of_nonneg_left s3_15 scaleBW,
    pushE,
    mul_le_mul_of_nonneg_left s3_15 scaleEW,
    mul_nonneg phu phu,
    mul_nonneg pdu pdu,
    mul_nonneg pwl pwl]

lemma proofD3 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 67/148 ≤ h) (_hu : h ≤ 1/2)
    (_dl : 41/111 ≤ d) (_du : d ≤ 11/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 365/444 ≤ h+d) (_wu : h+d ≤ 11/12)
    (r : SingleLoss h s t d (67/148)) : False := by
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

lemma proofD4 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 13/24)
    (_dl : 5/12 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1)
    (r : SingleLoss h s t d (67/148)) : False := by
  have pushtop := r.top
  simp only [special,baseline,offset,limit] at pushtop
  have v25 := line25 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w53 := line53 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s25_53 : d+((4*(h-d))+(4-4*(h+d)))/2 ≤ s := by
    linarith only [v25,w53,_z]
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushtop,
    s25_53,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pvu,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pvu]

lemma proofD5 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 67/148 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 9/32 ≤ d) (_du : d ≤ 11/24)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 37/96)
    (_wl : 869/1184 ≤ h+d) (_wu : h+d ≤ 1)
    (r : SingleLoss h s t d (67/148)) : False := by
  have pushtop := r.top
  simp only [special,baseline,offset,limit] at pushtop
  have pushB := r.single
  simp only [margin,gap,offset,limit] at pushB
  have scaleBW : 0 ≤ (10/148+3*(39/148)/2-h/2+((67/148)-(h+2*(39/148))/3)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v13 := line13 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w15 := line15 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s13_15 : d+(((h-d)+1/4)+(2-2*(h+d)))/2 ≤ s := by
    linarith only [v13,w15,_z]
  have phl := sub_nonneg.mpr _hl
  have pdl := sub_nonneg.mpr _dl
  have pwl := sub_nonneg.mpr _wl
  have pvl := sub_nonneg.mpr _vl
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushtop,
    s13_15,
    pushB,
    _mom.improved,
    mul_le_mul_of_nonneg_left s13_15 scaleBW,
    mul_nonneg phl pdl,
    mul_nonneg pdl pwl,
    mul_nonneg pvl pwu,
    mul_nonneg pwu pwu]

lemma zoneD (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (mom : Moments h s t d y) (g : Admissible (2*d) y)
    (z : s = d+(a+b)/2)
    (_l : 67/148 ≤ h) (_u : h ≤ 2/3) (_m : 1/10 ≤ d) (_n : d ≤ h) (_bnd : h+d ≤ 1)
    (r : SingleLoss h s t d (67/148)) : False := by
  rcases le_total (h+d) (2/3) with cut2|cut2
  · exact proofD1 e f mom g z (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
  · rcases le_total (d) (9/32) with cut4|cut4
    · exact proofD2 e f mom g z (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
    · rcases le_total (h-d) (1/12) with cut6|cut6
      · rcases le_total (h+d) (11/12) with cut8|cut8
        · exact proofD3 e f mom g z (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
        · exact proofD4 e f mom g z (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact proofD5 e f mom g z (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.TripleFC
