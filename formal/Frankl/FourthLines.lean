module

public import Frankl.FourthMargins

/-!
# Further affine bounds for the edge profile
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {x y h d s m l N t u a b W H J : ℝ}

lemma line28 (p : Admissible x y) (_l : 13/48 ≤ x) (_u : x ≤ 1/3) :
    x+5/16 ≤ y := by
  have a := ((middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line32 (p : Admissible x y) (_l : 17/24 ≤ x) (_u : x ≤ 3/4) :
    11/4-3*x ≤ y := by
  have a := (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line45 (p : Admissible x y) (_l : 5/6 ≤ x) (_u : x ≤ 23/24) :
    17/8-2*x ≤ y := by
  have a := ((twice p.reflect
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line54 (p : Admissible x y) (_l : 19/24 ≤ x) (_u : x ≤ 7/8) :
    17/8-2*x ≤ y := by
  have a := (middle_scale (twice p.reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line62 (p : Admissible x y) (_l : 2/3 ≤ x) (_u : x ≤ 35/48) :
    21/16-x ≤ y := by
  have a := ((middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line74 (p : Admissible x y) (_l : 25/96 ≤ x) (_u : x ≤ 7/24) :
    2*x+1/32 ≤ y := by
  have a := ((twice (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line107 (p : Admissible x y) (_l : 11/12 ≤ x) (_u : x ≤ 47/48) :
    49/16-3*x ≤ y := by
  have a := ((twice (twice p.reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line122 (p : Admissible x y) (_l : 23/24 ≤ x) (_u : x ≤ 1) :
    5-5*x ≤ y := by
  have a := (twice p.reflect
    (by linarith only [_l,_u])).before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line128 (p : Admissible x y) (_l : 1/96 ≤ x) (_u : x ≤ 1/24) :
    4*x+1/32 ≤ y := by
  have a := ((twice (twice (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line142 (p : Admissible x y) (_l : 17/24 ≤ x) (_u : x ≤ 71/96) :
    65/32-2*x ≤ y := by
  have a := ((twice (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line156 (p : Admissible x y) (_l : 23/48 ≤ x) (_u : x ≤ 1/2) :
    5/2-4*x ≤ y := by
  have a := (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line160 (p : Admissible x y) (_l : 3/4 ≤ x) (_u : x ≤ 37/48) :
    2*x-1 ≤ y := by
  have a := (middle_scale (twice p.reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line161 (p : Admissible x y) (_l : 35/48 ≤ x) (_u : x ≤ 3/4) :
    7/2-4*x ≤ y := by
  have a := (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line213 (p : Admissible x y) (_l : 3/4 ≤ x) (_u : x ≤ 19/24) :
    x-1/4 ≤ y := by
  have a := (middle_scale (twice p.reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line255 (p : Admissible x y) (_l : 47/48 ≤ x) (_u : x ≤ 1) :
    6-6*x ≤ y := by
  have a := (twice (twice p.reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line269 (p : Admissible x y) (_l : 1/192 ≤ x) (_u : x ≤ 1/48) :
    5*x+1/64 ≤ y := by
  have a := ((twice (twice (twice (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line289 (p : Admissible x y) (_l : 73/192 ≤ x) (_u : x ≤ 19/48) :
    x+17/64 ≤ y := by
  have a := ((middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line296 (p : Admissible x y) (_l : 35/48 ≤ x) (_u : x ≤ 143/192) :
    177/64-3*x ≤ y := by
  have a := ((twice (twice (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line319 (p : Admissible x y) (_l : 71/96 ≤ x) (_u : x ≤ 3/4) :
    17/4-5*x ≤ y := by
  have a := (twice (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line469 (p : Admissible x y) (_l : 145/384 ≤ x) (_u : x ≤ 37/96) :
    2*x-15/128 ≤ y := by
  have a := ((twice (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

end Frankl.QuarterFC
