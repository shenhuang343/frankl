module

public import Frankl.TripleLines

/-!
# Saturation below the cap
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {x y h d s t a b : ℝ}

lemma proofE1 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_z : s = d+(a+b)/2)
    (_hl : 39/148 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 1/10 ≤ d) (_du : d ≤ 5/16)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 261/740)
    (_wl : 269/740 ≤ h+d) (_wu : h+d ≤ 453/592)
    (r : CapLoss h s d h) : False := by
  have pushcond := r.condition
  simp only [cap,limit] at pushcond
  have phu := sub_nonneg.mpr _hu
  have pvu := sub_nonneg.mpr _vu
  have pdu := sub_nonneg.mpr _du
  have pvl := sub_nonneg.mpr _vl
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushcond,
    mul_nonneg phu pvu,
    mul_nonneg pdu pvl,
    mul_nonneg pdu pvu,
    mul_nonneg pvl pwu]

lemma proofE2 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_z : s = d+(a+b)/2)
    (_hl : 5/16 ≤ h) (_hu : h ≤ 7/16)
    (_dl : 5/16 ≤ d) (_du : d ≤ 3/8)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/8)
    (_wl : 5/8 ≤ h+d) (_wu : h+d ≤ 3/4)
    (r : CapLoss h s d h) : False := by
  have pushcap := r.capless
  simp only [baseline,offset,limit,cap] at pushcap
  have pushcond := r.condition
  simp only [cap,limit] at pushcond
  have v2 := line2 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w21 := line21 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s2_21 : d+((3*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v2,w21,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwu := sub_nonneg.mpr _wu
  linarith only [pushcap,
    s2_21,
    pushcond,
    mul_nonneg phl pvl,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pvu,
    mul_nonneg pwu pwu]

lemma proofE3 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_z : s = d+(a+b)/2)
    (_hl : 3/8 ≤ h) (_hu : h ≤ 67/148)
    (_dl : 5/16 ≤ d) (_du : d ≤ 67/148)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 83/592)
    (_wl : 3/4 ≤ h+d) (_wu : h+d ≤ 67/74)
    (r : CapLoss h s d h) : False := by
  have pushcap := r.capless
  simp only [baseline,offset,limit,cap] at pushcap
  have v2 := line2 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w17 := line17 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s2_17 : d+((3*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v2,w17,_z]
  have phl := sub_nonneg.mpr _hl
  have pdl := sub_nonneg.mpr _dl
  have pvl := sub_nonneg.mpr _vl
  have pdu := sub_nonneg.mpr _du
  linarith only [pushcap,
    s2_17,
    mul_nonneg phl phl,
    mul_nonneg phl pdl,
    mul_nonneg phl pvl,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pvl]

lemma zoneE (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (z : s = d+(a+b)/2)
    (_l : 39/148 ≤ h) (_u : h ≤ 67/148) (_m : 1/10 ≤ d) (_n : d ≤ h) (_bnd : h+d ≤ 1)
    (r : CapLoss h s d h) : False := by
  rcases le_total (d) (5/16) with cut2|cut2
  · exact proofE1 e f z (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
  · rcases le_total (h+d) (3/4) with cut4|cut4
    · exact proofE2 e f z (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact proofE3 e f z (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.TripleFC
