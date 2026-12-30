module

public import Frankl.PairArc

/-!
# Endpoint and interior comparisons for the curve
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}

lemma increasing (a : 1/8 ≤ x) (l : x ≤ y) (h : y ≤ 1/2) :
    curve x ≤ curve y ∧ curve y ≤ curve x + 2*(y-x) := by
  have v (s t : ℝ) (i : 1/8 ≤ s) (j : s ≤ t) (k : t ≤ 1/4) :
      curve s ≤ curve t ∧ curve t ≤ curve s + 2*(t-s) := by
    rw [medium i (j.trans k),medium (i.trans j) k]
    unfold mid
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr j)
        (show 0 ≤ s+t+3/2 by linarith only [i,j])]
    linarith only [mul_nonneg (sub_nonneg.mpr j)
      (show 0 ≤ 1/2-s-t by linarith only [k,j])]
  rcases le_total y (1/4) with b|b
  · exact v x y a l b
  rcases le_total x (1/4) with c|c
  · have w := v x (1/4) a c le_rfl
    rw [large le_rfl (by norm_num)] at w
    rw [large b h]
    unfold finish at *
    constructor <;> linarith only [w.1,w.2,b]
  rw [large c (l.trans h),large b h]
  unfold finish
  constructor <;> linarith only [l]

lemma lower_line (a : 0 ≤ x) (b : x ≤ 1/4) : 3*x ≤ curve x := by
  rcases le_total x (1/8) with h|h
  · rw [small a h]
    unfold start
    linarith only [a,mul_nonneg a (show 0 ≤ 1/8-x by linarith only [h])]
  rw [medium h b]
  unfold mid
  linarith only [mul_nonneg (show 0 ≤ 1/4-x by linarith only [b])
    (show 0 ≤ 5/4-x by linarith only [b])]

lemma interior (a : 1/8 ≤ x-d) (b : x ≤ 1/2) (u : 0 ≤ d) (v : d ≤ 1/4) :
    2*curve x ≤ curve (x-d)+curve (x+d)+2*(d+d^2) := by
  have f := (increasing a (show x-d ≤ x by linarith only [u]) b).2
  have j : 1/8 ≤ x := by linarith only [a,u]
  rcases le_total (x+d) (1/2) with h|h
  · have g := (increasing j (show x ≤ x+d by linarith only [u]) h).1
    linarith only [f,g,sq_nonneg d]
  rw [← reflect (x+d)]
  rcases le_total x (1-(x+d)) with y|y
  · have g := (increasing j y (by linarith only [h])).1
    linarith only [f,g,sq_nonneg d]
  have l : 3/8 ≤ x := by linarith only [y,v]
  rw [large (by linarith only [l]) b,
    large (show 1/4 ≤ 1-(x+d) by linarith only [v,b]) (by linarith only [h])]
  rcases le_total (x-d) (1/4) with p|p
  · have q := (increasing a p (by norm_num)).2
    rw [large le_rfl (by norm_num)] at q
    unfold finish at *
    linarith only [l,v,b,q,sq_nonneg d]
  rw [large p (by linarith only [b,u])]
  unfold finish
  linarith only [b,u,sq_nonneg d]

lemma wide (b : x ≤ 1/2) (u : 1/4 ≤ d) (v : d ≤ x) :
    2*curve x ≤ curve (x-d)+curve (x+d)+2*(3*d/4+2*d^2) := by
  have h := lower_line (sub_nonneg.mpr v) (by linarith only [b,u])
  rw [large (u.trans v) b,← reflect (x+d)]
  rcases le_total (1-(x+d)) (1/4) with w|w
  · have g := lower_line (show 0 ≤ 1-(x+d) by linarith only [v,b]) w
    unfold finish
    linarith only [h,g,b,v,sq_nonneg (d-1/2)]
  rw [large w (by linarith only [u,v])]
  unfold finish
  linarith only [h,v,u,sq_nonneg (d-1/4)]

lemma full_span (a : 0 ≤ x) (b : x ≤ 1/4) :
    2*curve x ≤ curve (x-x)+curve (x+x)+2*(x+x^2) := by
  rw [sub_self,small le_rfl (by norm_num)]
  rcases le_total x (1/16) with p|p
  · rw [small a (by linarith only [p]),small (show 0 ≤ x+x by linarith only [a])
      (by linarith only [p])]
    unfold start
    linarith only [a,mul_nonneg a (show 0 ≤ 1/16-x by linarith only [p])]
  rcases le_total x (1/8) with h|h
  · rw [small a h,medium (show 1/8 ≤ x+x by linarith only [p]) (by linarith only [h])]
    unfold mid start
    linarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 5/4-7*x by linarith only [h])]
  rw [medium h b,large (show 1/4 ≤ x+x by linarith only [h]) (by linarith only [b])]
  unfold mid start finish
  exact le_of_eq (by ring)

end Frankl.PairFC
