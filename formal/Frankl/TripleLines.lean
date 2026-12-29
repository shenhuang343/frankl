module

public import Frankl.TripleMargins

/-!
# Additional bounds on the cube edge profile
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {x y h d s t a b : ℝ}

lemma line11 (p : Admissible x y) (_l : 1/4 ≤ x) (_u : x ≤ 7/24) :
    3*x-1/4 ≤ y := by
  have a := (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line17 (p : Admissible x y) (_l : 2/3 ≤ x) (_u : x ≤ 11/12) :
    5/4-x ≤ y := by
  have a := (p.reflect.after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line53 (p : Admissible x y) (_l : 11/12 ≤ x) (_u : x ≤ 1) :
    4-4*x ≤ y := by
  have a := p.reflect.before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line70 (p : Admissible x y) (_l : 31/48 ≤ x) (_u : x ≤ 11/16) :
    21/16-x ≤ y := by
  have a := (middle_scale (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line87 (p : Admissible x y) (_l : 41/96 ≤ x) (_u : x ≤ 7/16) :
    31/16-3*x ≤ y := by
  have a := (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line132 (p : Admissible x y) (_l : 5/24 ≤ x) (_u : x ≤ 23/96) :
    17/32 ≤ y := by
  have a := ((middle_scale (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line137 (p : Admissible x y) (_l : 11/24 ≤ x) (_u : x ≤ 47/96) :
    49/32-2*x ≤ y := by
  have a := ((twice (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line145 (p : Admissible x y) (_l : 0 ≤ x) (_u : x ≤ 1/48) :
    6*x ≤ y := by
  have a := (twice (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line150 (p : Admissible x y) (_l : 19/96 ≤ x) (_u : x ≤ 7/32) :
    17/32 ≤ y := by
  have a := (middle_scale (middle_scale (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line188 (p : Admissible x y) (_l : 5/8 ≤ x) (_u : x ≤ 61/96) :
    3*x-5/4 ≤ y := by
  have a := (middle_scale (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line300 (p : Admissible x y) (_l : 121/192 ≤ x) (_u : x ≤ 31/48) :
    x+1/64 ≤ y := by
  have a := ((middle_scale (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line313 (p : Admissible x y) (_l : 47/96 ≤ x) (_u : x ≤ 1/2) :
    3-5*x ≤ y := by
  have a := (twice (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])).before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line434 (p : Admissible x y) (_l : 163/384 ≤ x) (_u : x ≤ 167/384) :
    193/128-2*x ≤ y := by
  have a := (twice (twice (middle_scale (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line447 (p : Admissible x y) (_l : 1/2 ≤ x) (_u : x ≤ 49/96) :
    5*x-2 ≤ y := by
  have a := (twice (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])).before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line481 (p : Admissible x y) (_l : 241/384 ≤ x) (_u : x ≤ 61/96) :
    2*x-79/128 ≤ y := by
  have a := ((twice (middle_scale (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

end Frankl.TripleFC
