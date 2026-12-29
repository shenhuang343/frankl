module

public import Frankl.SectionWeights

/-!
# Supporting lines for the binary edge profile
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC

variable {x y h d s a b : ℝ}

lemma line2 (p : Admissible x y) (_l : 0 ≤ x) (_u : x ≤ 1/6) :
    3*x ≤ y := by
  have a := p.tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line6 (p : Admissible x y) (_l : 0 ≤ x) (_u : x ≤ 1/3) :
    2*x ≤ y := by
  have a := p.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line26 (p : Admissible x y) (_l : 1/8 ≤ x) (_u : x ≤ 5/24) :
    2*x+1/8 ≤ y := by
  have a := (middle_scale (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line60 (p : Admissible x y) (_l : 5/12 ≤ x) (_u : x ≤ 23/48) :
    17/16-x ≤ y := by
  have a := ((middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line69 (p : Admissible x y) (_l : 19/48 ≤ x) (_u : x ≤ 7/16) :
    17/16-x ≤ y := by
  have a := (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line78 (p : Admissible x y) (_l : 11/48 ≤ x) (_u : x ≤ 1/4) :
    1-2*x ≤ y := by
  have a := (middle_scale (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line86 (p : Admissible x y) (_l : 35/96 ≤ x) (_u : x ≤ 3/8) :
    7/4-3*x ≤ y := by
  have a := (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line96 (p : Admissible x y) (_l : 19/48 ≤ x) (_u : x ≤ 23/48) :
    17/16-x ≤ y := by
  have a := (twice (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line120 (p : Admissible x y) (_l : 37/96 ≤ x) (_u : x ≤ 41/96) :
    21/32 ≤ y := by
  have a := (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.center
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line125 (p : Admissible x y) (_l : 61/96 ≤ x) (_u : x ≤ 65/96) :
    21/32 ≤ y := by
  have a := (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).center
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line127 (p : Admissible x y) (_l : 9/16 ≤ x) (_u : x ≤ 29/48) :
    x+1/16 ≤ y := by
  have a := (middle_scale (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line155 (p : Admissible x y) (_l : 17/48 ≤ x) (_u : x ≤ 3/8) :
    11/8-2*x ≤ y := by
  have a := (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line186 (p : Admissible x y) (_l : 3/8 ≤ x) (_u : x ≤ 37/96) :
    3*x-1/2 ≤ y := by
  have a := (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line234 (p : Admissible x y) (_l : 49/96 ≤ x) (_u : x ≤ 13/24) :
    2*x-15/32 ≤ y := by
  have a := ((twice (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line244 (p : Admissible x y) (_l : 37/192 ≤ x) (_u : x ≤ 41/192) :
    x+21/64 ≤ y := by
  have a := (middle_scale (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.center
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line254 (p : Admissible x y) (_l : 3/8 ≤ x) (_u : x ≤ 19/48) :
    2*x-1/8 ≤ y := by
  have a := (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line265 (p : Admissible x y) (_l : 5/8 ≤ x) (_u : x ≤ 31/48) :
    2*x-5/8 ≤ y := by
  have a := (middle_scale (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line366 (p : Admissible x y) (_l : 43/192 ≤ x) (_u : x ≤ 47/192) :
    49/64-x ≤ y := by
  have a := (twice (twice (middle_scale (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line389 (p : Admissible x y) (_l : 29/48 ≤ x) (_u : x ≤ 5/8) :
    15/8-2*x ≤ y := by
  have a := (middle_scale (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line417 (p : Admissible x y) (_l : 97/192 ≤ x) (_u : x ≤ 25/48) :
    3*x-63/64 ≤ y := by
  have a := ((twice (twice (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line427 (p : Admissible x y) (_l : 139/384 ≤ x) (_u : x ≤ 143/384) :
    177/128-2*x ≤ y := by
  have a := (twice (twice (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line497 (p : Admissible x y) (_l : 115/192 ≤ x) (_u : x ≤ 119/192) :
    81/64-x ≤ y := by
  have a := (twice (middle_scale (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line514 (p : Admissible x y) (_l : 145/384 ≤ x) (_u : x ≤ 149/384) :
    2*x-15/128 ≤ y := by
  have a := (twice (twice (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

end Frankl.DeepFC
