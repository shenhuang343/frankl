module

public import Frankl.ProfileScales

/-!
# Supporting lines for the binary edge profile
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights EdgeStability DenseFC FinerFC

variable {x y h d s a b : ℝ}

lemma line1 (p : Admissible x y) (_l : 0 ≤ x) (_u : x ≤ 2/3) :
    x ≤ y := by
  have a := p.unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line3 (p : Admissible x y) (_l : 1/6 ≤ x) (_u : x ≤ 5/6) :
    1/2 ≤ y := by
  have a := p.plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line4 (p : Admissible x y) (_l : 1/3 ≤ x) (_u : x ≤ 1) :
    1-x ≤ y := by
  have a := p.reflect.unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line7 (p : Admissible x y) (_l : 1/12 ≤ x) (_u : x ≤ 1/3) :
    x+1/4 ≤ y := by
  have a := (p.after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line9 (p : Admissible x y) (_l : 1/4 ≤ x) (_u : x ≤ 5/12) :
    x+1/4 ≤ y := by
  have a := (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line10 (p : Admissible x y) (_l : 5/6 ≤ x) (_u : x ≤ 1) :
    3-3*x ≤ y := by
  have a := p.reflect.tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line13 (p : Admissible x y) (_l : 1/12 ≤ x) (_u : x ≤ 5/12) :
    x+1/4 ≤ y := by
  have a := (twice p
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line15 (p : Admissible x y) (_l : 2/3 ≤ x) (_u : x ≤ 1) :
    2-2*x ≤ y := by
  have a := p.reflect.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line19 (p : Admissible x y) (_l : 7/24 ≤ x) (_u : x ≤ 11/24) :
    5/8 ≤ y := by
  have a := p.center
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line21 (p : Admissible x y) (_l : 7/12 ≤ x) (_u : x ≤ 3/4) :
    5/4-x ≤ y := by
  have a := (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

lemma line22 (p : Admissible x y) (_l : 1/24 ≤ x) (_u : x ≤ 1/6) :
    2*x+1/8 ≤ y := by
  have a := ((twice p
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line25 (p : Admissible x y) (_l : 0 ≤ x) (_u : x ≤ 1/12) :
    4*x ≤ y := by
  have a := p.before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line31 (p : Admissible x y) (_l : 11/24 ≤ x) (_u : x ≤ 1/2) :
    2-3*x ≤ y := by
  have a := (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line35 (p : Admissible x y) (_l : 7/12 ≤ x) (_u : x ≤ 11/12) :
    5/4-x ≤ y := by
  have a := (twice p.reflect
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line38 (p : Admissible x y) (_l : 1/24 ≤ x) (_u : x ≤ 5/24) :
    2*x+1/8 ≤ y := by
  have a := (twice (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line40 (p : Admissible x y) (_l : 13/24 ≤ x) (_u : x ≤ 17/24) :
    5/8 ≤ y := by
  have a := p.reflect.center
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line48 (p : Admissible x y) (_l : 7/48 ≤ x) (_u : x ≤ 11/48) :
    x+5/16 ≤ y := by
  have a := (twice p
    (by linarith only [_l,_u])).center
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line52 (p : Admissible x y) (_l : 5/12 ≤ x) (_u : x ≤ 1/2) :
    3/2-2*x ≤ y := by
  have a := (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line56 (p : Admissible x y) (_l : 1/48 ≤ x) (_u : x ≤ 1/12) :
    3*x+1/16 ≤ y := by
  have a := ((twice (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])).after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line64 (p : Admissible x y) (_l : 0 ≤ x) (_u : x ≤ 1/24) :
    5*x ≤ y := by
  have a := (twice p
    (by linarith only [_l,_u])).before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line71 (p : Admissible x y) (_l : 1/2 ≤ x) (_u : x ≤ 13/24) :
    3*x-1 ≤ y := by
  have a := (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.tiny
    (by linarith only [_l,_u])
  linarith only [a]

lemma line79 (p : Admissible x y) (_l : 1/4 ≤ x) (_u : x ≤ 13/48) :
    4*x-1/2 ≤ y := by
  have a := (middle_scale p
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line102 (p : Admissible x y) (_l : 1/2 ≤ x) (_u : x ≤ 7/12) :
    2*x-1/2 ≤ y := by
  have a := (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line111 (p : Admissible x y) (_l : 25/48 ≤ x) (_u : x ≤ 7/12) :
    x+1/16 ≤ y := by
  have a := ((middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.after
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).1
  linarith only [a]

lemma line117 (p : Admissible x y) (_l : 5/24 ≤ x) (_u : x ≤ 1/4) :
    3/4-x ≤ y := by
  have a := (middle_scale (twice p
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.small
    (by linarith only [_l,_u])
  linarith only [a]

lemma line197 (p : Admissible x y) (_l : 25/48 ≤ x) (_u : x ≤ 29/48) :
    x+1/16 ≤ y := by
  have a := (twice (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u])).plate
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])
  linarith only [a]

lemma line266 (p : Admissible x y) (_l : 1/2 ≤ x) (_u : x ≤ 25/48) :
    4*x-3/2 ≤ y := by
  have a := (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect.before
    (by linarith only [_l,_u])
  linarith only [a]

lemma line267 (p : Admissible x y) (_l : 17/32 ≤ x) (_u : x ≤ 53/96) :
    2*x-15/32 ≤ y := by
  have a := (middle_scale (twice (middle_scale p.reflect
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).reflect
    (by linarith only [_l,_u]))
    (by linarith only [_l,_u])
    (by linarith only [_l,_u])).unit
    (by linarith only [_l,_u])
  linarith only [a]

end Frankl.SharpFC
