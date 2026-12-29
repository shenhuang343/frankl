module

public import Frankl.TripleLines

/-!
# Saturation above the cap
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {x y h d s t a b : ℝ}

lemma proofF1 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_z : s = d+(a+b)/2)
    (_hl : 67/148 ≤ h) (_hu : h ≤ 13/24)
    (_dl : 127/444 ≤ d) (_du : d ≤ 11/24)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 82/111 ≤ h+d) (_wu : h+d ≤ 11/12)
    (r : CapLoss h s d (67/148)) : False := by
  have pushcap := r.capless
  simp only [baseline,offset,limit,cap] at pushcap
  have v2 := line2 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w17 := line17 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s2_17 : d+((3*(h-d))+(5/4-(h+d)))/2 ≤ s := by
    linarith only [v2,w17,_z]
  have phl := sub_nonneg.mpr _hl
  have pvl := sub_nonneg.mpr _vl
  have pvu := sub_nonneg.mpr _vu
  have pwl := sub_nonneg.mpr _wl
  linarith only [pushcap,
    s2_17,
    mul_nonneg phl pvl,
    mul_nonneg phl pvu,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pwl]

lemma proofF2 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_z : s = d+(a+b)/2)
    (_hl : 11/24 ≤ h) (_hu : h ≤ 7/12)
    (_dl : 3/8 ≤ d) (_du : d ≤ 1/2)
    (_vl : 0 ≤ h-d) (_vu : h-d ≤ 1/6)
    (_wl : 11/12 ≤ h+d) (_wu : h+d ≤ 1)
    (r : CapLoss h s d (67/148)) : False := by
  have pushcap := r.capless
  simp only [baseline,offset,limit,cap] at pushcap
  have v2 := line2 _e (by linarith only [_vl,_vu]) (by linarith only [_vl,_vu])
  have w53 := line53 _f (by linarith only [_wl,_wu]) (by linarith only [_wl,_wu])
  have s2_53 : d+((3*(h-d))+(4-4*(h+d)))/2 ≤ s := by
    linarith only [v2,w53,_z]
  have phu := sub_nonneg.mpr _hu
  have pvl := sub_nonneg.mpr _vl
  have pdu := sub_nonneg.mpr _du
  have pvu := sub_nonneg.mpr _vu
  linarith only [pushcap,
    s2_53,
    mul_nonneg phu pvl,
    mul_nonneg pdu pvu,
    mul_nonneg pvl pvl,
    mul_nonneg pvl pvu]

lemma proofF3 (_e : Admissible (h-d) a) (_f : Admissible (h+d) b)
    (_z : s = d+(a+b)/2)
    (_hl : 67/148 ≤ h) (_hu : h ≤ 2/3)
    (_dl : 1/10 ≤ d) (_du : d ≤ 5/12)
    (_vl : 1/6 ≤ h-d) (_vu : h-d ≤ 17/30)
    (_wl : 409/740 ≤ h+d) (_wu : h+d ≤ 1)
    (r : CapLoss h s d (67/148)) : False := by
  have pushcond := r.condition
  simp only [cap,limit] at pushcond
  have phl := sub_nonneg.mpr _hl
  have pvu := sub_nonneg.mpr _vu
  have pdl := sub_nonneg.mpr _dl
  have pvl := sub_nonneg.mpr _vl
  have pdu := sub_nonneg.mpr _du
  linarith only [pushcond,
    mul_nonneg phl pvu,
    mul_nonneg pdl pvl,
    mul_nonneg pdu pvl,
    mul_nonneg pvl pvl]

lemma zoneF (e : Admissible (h-d) a) (f : Admissible (h+d) b)
    (z : s = d+(a+b)/2)
    (_l : 67/148 ≤ h) (_u : h ≤ 2/3) (_m : 1/10 ≤ d) (_n : d ≤ h) (_bnd : h+d ≤ 1)
    (r : CapLoss h s d (67/148)) : False := by
  rcases le_total (h-d) (1/6) with cut2|cut2
  · rcases le_total (h+d) (11/12) with cut4|cut4
    · exact proofF1 e f z (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
    · exact proofF2 e f z (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r
  · exact proofF3 e f z (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r

end Frankl.TripleFC
