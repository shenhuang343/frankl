module

public import Frankl.TripleLines

/-!
# One large direction below the cap
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {x y h d s t a b : ℝ}

lemma proofC1 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 17/64)
    (_dl : 275/1184 ≤ d) (_du : d ≤ 35/148)
    (_vl : 1/37 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 587/1184 ≤ h+d) (_wu : h+d ≤ 1/2)
    (r : SingleLoss h s t d h) : False := by
  have pushE := r.tilted
  simp only [margin,tilt,gap,offset,limit] at pushE
  have scaleEV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-(h-3*(39/148)/2-(h-d)/6)-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v56 := line56 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w313 := line313 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y60 := line60 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s56_313 : d+((3*(h-d)+1/16)+(3-5*(h+d)))/2 ≤ s := by
    linarith only [v56,w313,_z]
  have phu := sub_nonneg.mpr _hu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushE,
    y60,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s56_313 scaleEV,
    mul_nonneg phu pdu,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pvu,
    mul_nonneg pvl pwu,
    mul_nonneg pvu pwu]

lemma proofC2 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 55/192)
    (_dl : 15/64 ≤ d) (_du : d ≤ 13/48)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 1/2 ≤ h+d) (_wu : h+d ≤ 13/24)
    (r : SingleLoss h s t d h) : False := by
  have pushE := r.tilted
  simp only [margin,tilt,gap,offset,limit] at pushE
  have scaleEW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-(h-3*(39/148)/2-(h-d)/6)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v64 := line64 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w71 := line71 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s64_71 : d+((5*(h-d))+(3*(h+d)-1))/2 ≤ s := by
    linarith only [v64,w71,_z]
  have phl := sub_nonneg.mpr _hl
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  linarith only [pushE,
    _mom.improved,
    mul_le_mul_of_nonneg_left s64_71 scaleEW,
    mul_nonneg phl pdu,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pvl pvl]

lemma proofC3 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 13/48 ≤ h) (_hu : h ≤ 31/96)
    (_dl : 49/192 ≤ d) (_du : d ≤ 7/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 13/24 ≤ h+d) (_wu : h+d ≤ 59/96)
    (r : SingleLoss h s t d h) : False := by
  have pushE := r.tilted
  simp only [margin,tilt,gap,offset,limit] at pushE
  have scaleEV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-(h-3*(39/148)/2-(h-d)/6)-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have scaleEW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-(h-3*(39/148)/2-(h-d)/6)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v64 := line64 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w40 := line40 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y102 := line102 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s64_40 : d+((5*(h-d))+(5/8))/2 ≤ s := by
    linarith only [v64,w40,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pwl := sub_nonneg.mpr _wl
  have phu := sub_nonneg.mpr _hu
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushE,
    y102,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s64_40 scaleEV,
    _mom.improved,
    mul_le_mul_of_nonneg_left s64_40 scaleEW,
    mul_nonneg phl pvl,
    mul_nonneg phl pwl,
    mul_nonneg phu pvl,
    mul_nonneg pvl pwu]

lemma proofC4 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 7/24 ≤ h) (_hu : h ≤ 83/192)
    (_dl : 7/24 ≤ d) (_du : d ≤ 5/12)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/32)
    (_wl : 7/12 ≤ h+d) (_wu : h+d ≤ 5/6)
    (r : SingleLoss h s t d h) : False := by
  have pushB := r.single
  simp only [margin,gap,offset,limit] at pushB
  have scaleBV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v64 := line64 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w3 := line3 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y3 := line3 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s64_3 : d+((5*(h-d))+(1/2))/2 ≤ s := by
    linarith only [v64,w3,_z]
  have y35 := line35 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushB,
    y3,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s64_3 scaleBV,
    y35,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pvl pwl]

lemma proofC5 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 20/111 ≤ d) (_du : d ≤ 77/192)
    (_vl : 1/32 ≤ h-d) (_vu : h-d ≤ 1/12)
    (_wl : 197/444 ≤ h+d) (_wu : h+d ≤ 5/6)
    (r : SingleLoss h s t d h) : False := by
  have pushB := r.single
  simp only [margin,gap,offset,limit] at pushB
  have scaleBW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have pushE := r.tilted
  simp only [margin,tilt,gap,offset,limit] at pushE
  have scaleEW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-(h-3*(39/148)/2-(h-d)/6)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v56 := line56 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w3 := line3 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s56_3 : d+((3*(h-d)+1/16)+(1/2))/2 ≤ s := by
    linarith only [v56,w3,_z]
  have phl := sub_nonneg.mpr _hl
  have phu := sub_nonneg.mpr _hu
  have pvl := sub_nonneg.mpr _vl
  have pdl := sub_nonneg.mpr _dl
  have pdu := sub_nonneg.mpr _du
  linarith only [pushB,
    _mom.improved,
    mul_le_mul_of_nonneg_left s56_3 scaleBW,
    pushE,
    mul_le_mul_of_nonneg_left s56_3 scaleEW,
    mul_nonneg phl phl,
    mul_nonneg phu pvl,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pvl]

lemma proofC6 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 5/12 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 169/444 ≤ d) (_du : d ≤ 7/16)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 8/111)
    (_wl : 5/6 ≤ h+d) (_wu : h+d ≤ 7/8)
    (r : SingleLoss h s t d h) : False := by
  have pushE := r.tilted
  simp only [margin,tilt,gap,offset,limit] at pushE
  have scaleEV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-(h-3*(39/148)/2-(h-d)/6)-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have scaleEW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-(h-3*(39/148)/2-(h-d)/6)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v25 := line25 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w10 := line10 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y17 := line17 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s25_10 : d+((4*(h-d))+(3-3*(h+d)))/2 ≤ s := by
    linarith only [v25,w10,_z]
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushE,
    y17,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s25_10 scaleEV,
    _mom.improved,
    mul_le_mul_of_nonneg_left s25_10 scaleEW,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pwu pwu]

lemma proofC7 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 7/16 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 125/296 ≤ d) (_du : d ≤ 67/148)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 9/296)
    (_wl : 7/8 ≤ h+d) (_wu : h+d ≤ 67/74)
    (r : SingleLoss h s t d h) : False := by
  have pushE := r.tilted
  simp only [margin,tilt,gap,offset,limit] at pushE
  have scaleEV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-(h-3*(39/148)/2-(h-d)/6)-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have v64 := line64 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w17 := line17 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y10 := line10 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s64_17 : d+((5*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v64,w17,_z]
  have y17 := line17 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have pdl := sub_nonneg.mpr _dl
  have pwl := sub_nonneg.mpr _wl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushE,
    y10,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s64_17 scaleEV,
    y17,
    mul_nonneg pdl pwl,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pvu pwl]

lemma proofC8 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_mom : Moments h s t d y) (_g : Admissible (2*d) y)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 1/10 ≤ d) (_du : d ≤ 41/111)
    (_vl : 1/12 ≤ h-d) (_vu : h-d ≤ 261/740)
    (_wl : 269/740 ≤ h+d) (_wu : h+d ≤ 365/444)
    (r : SingleLoss h s t d h) : False := by
  have pushB := r.single
  simp only [margin,gap,offset,limit] at pushB
  have scaleBV : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-1/4) := by
    linarith only [_hl,_hu,_dl,_du]
  have scaleBW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have pushE := r.tilted
  simp only [margin,tilt,gap,offset,limit] at pushE
  have scaleEW : 0 ≤ (10/148+3*(39/148)/2-h/2+(h-(h+2*(39/148))/3)-(h-3*(39/148)/2-(h-d)/6)-1/8) := by
    linarith only [_hl,_hu,_dl,_du]
  have v13 := line13 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w3 := line3 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have y3 := line3 _g (by linarith only [_dl,_du]) (by linarith only [_dl,_du])
  have s13_3 : d+(((h-d)+1/4)+(1/2))/2 ≤ s := by
    linarith only [v13,w3,_z]
  have phl := sub_nonneg.mpr _hl
  have pdl := sub_nonneg.mpr _dl
  have pvl := sub_nonneg.mpr _vl
  linarith only [pushB,
    y3,
    _mom.derivative,
    mul_le_mul_of_nonneg_left s13_3 scaleBV,
    _mom.improved,
    mul_le_mul_of_nonneg_left s13_3 scaleBW,
    pushE,
    mul_le_mul_of_nonneg_left s13_3 scaleEW,
    mul_nonneg phl phl,
    mul_nonneg pdl pdl,
    mul_nonneg pvl pvl]

lemma zoneC (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (mom : Moments h s t d y) (g : Admissible (2*d) y)
    (z : s = d+(a+b)/2)
    (_l : 39/148 ≤ h) (_u : h ≤ 67/148) (_m : 1/10 ≤ d) (_n : d ≤ h) (_bnd : h+d ≤ 1)
    (r : SingleLoss h s t d h) : False := by
  rcases le_total (h-d) (1/12) with cut2|cut2
  · rcases le_total (h+d) (5/6) with cut4|cut4
    · rcases le_total (h-d) (1/32) with cut6|cut6
      · rcases le_total (d) (7/24) with cut8|cut8
        · rcases le_total (h+d) (13/24) with cut10|cut10
          · rcases le_total (h+d) (1/2) with cut12|cut12
            · exact proofC1 e f mom g z (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
            · exact proofC2 e f mom g z (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
          · exact proofC3 e f mom g z (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
        · exact proofC4 e f mom g z (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact proofC5 e f mom g z (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
    · rcases le_total (h+d) (7/8) with cut6|cut6
      · exact proofC6 e f mom g z (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
      · exact proofC7 e f mom g z (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
  · exact proofC8 e f mom g z (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.TripleFC
