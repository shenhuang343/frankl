module

public import Frankl.ThirtyOneData

/-!
# Further affine bounds for the edge profile
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

lemma line30 (p : Admissible x y) (_l : 5/16 ≤ x) (_u : x ≤ 17/48) :
    x+5/16 ≤ y := by
  have a := (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line33 (p : Admissible x y) (_l : 1/8 ≤ x) (_u : x ≤ 7/48) :
    4*x-1/8 ≤ y := by
  have a := (middle_scale (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line50 (p : Admissible x y) (_l : 13/48 ≤ x) (_u : x ≤ 17/48) :
    x+5/16 ≤ y := by
  have a := (twice (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line65 (p : Admissible x y) (_l : 1/16 ≤ x) (_u : x ≤ 5/48) :
    3*x+1/16 ≤ y := by
  have a := (middle_scale (twice (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line89 (p : Admissible x y) (_l : 19/24 ≤ x) (_u : x ≤ 23/24) :
    17/8-2*x ≤ y := by
  have a := (twice (twice p.reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line94 (p : Admissible x y) (_l : 1/48 ≤ x) (_u : x ≤ 5/48) :
    3*x+1/16 ≤ y := by
  have a := (twice (twice (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line113 (p : Admissible x y) (_l : 7/96 ≤ x) (_u : x ≤ 11/96) :
    2*x+5/32 ≤ y := by
  have a := (twice (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).center
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line164 (p : Admissible x y) (_l : 13/192 ≤ x) (_u : x ≤ 1/12) :
    3*x+5/64 ≤ y := by
  have a := ((middle_scale (twice (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line195 (p : Admissible x y) (_l : 43/48 ≤ x) (_u : x ≤ 47/48) :
    49/16-3*x ≤ y := by
  have a := (twice (twice (twice p.reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line216 (p : Admissible x y) (_l : 55/96 ≤ x) (_u : x ≤ 59/96) :
    21/32 ≤ y := by
  have a := (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.center
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line225 (p : Admissible x y) (_l : 23/24 ≤ x) (_u : x ≤ 95/96) :
    129/32-4*x ≤ y := by
  have a := ((twice (twice (twice p.reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line326 (p : Admissible x y) (_l : 59/96 ≤ x) (_u : x ≤ 5/8) :
    5/2-3*x ≤ y := by
  have a := (middle_scale (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.tiny
    (by linarith only [_l,_u])
  linarith only [a]

end Frankl.NearQuarter
