module

public import Frankl.PairDoubleMoment
public import Frankl.PairTopProfile

/-!
# Replacing the total boundary by a lower bound in a weighted test
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma lost (v : a ≤ b) (k : b ≤ 1) :
    moment u a - (b-a)/2 ≤ moment u b := by
  unfold moment
  linarith only [v,mul_nonneg (sub_nonneg.mpr v) (show 0 ≤ 2-a-b by linarith only [v,k])]

lemma replace_line (x₀ : t ≤ s) (x₁ : s ≤ 1) (v : moment u s ≤ T)
    (z : 0 ≤ b) (e : b/2 ≤ a) (g : a*s+b*T ≤ x) :
    a*t+b*moment u t ≤ x := by
  have h := (lost x₀ x₁).trans v
  linarith only [g,mul_le_mul_of_nonneg_left h z,
    mul_nonneg (sub_nonneg.mpr x₀) (sub_nonneg.mpr e)]

lemma pay_line (x₀ : t ≤ s) (x₁ : s ≤ 1) (v : moment u s ≤ T)
    (z : 0 ≤ b) (e : b/2 ≤ a) (g : a*s+b*T ≤ x)
    (c : 540*u ≤ a*t+b*moment u t) : 540*u ≤ x :=
  c.trans (replace_line x₀ x₁ v z e g)

lemma extra_quarter (p : Admissible u s) (l : 1/12 ≤ u) (h : u ≤ 1/8) :
    u+1/4 ≤ s := by
  have e := p.double (by linarith only [l]) (by linarith only [h])
  linarith only [e.plate (by linarith only [l]) (by linarith only [h])]

lemma low_bill (p : Admissible u s) (h : u ≤ 1/8)
    (v : moment u s ≤ T) (a : 135*s ≤ x) (b : (120+240*u)*s+240*T ≤ x) :
    540*u ≤ x := by
  by_cases z : 4*u ≤ s
  · linarith only [a,z]
  have t : 1/12 ≤ u := le_of_not_ge (fun k => z (p.before k))
  apply pay_line (extra_quarter p t h)
    (by linarith only [z,h]) v (by norm_num) (by linarith only [t]) b
  unfold moment
  linarith only [h,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u by linarith only [t])]

lemma clipped_bill (p : Admissible u s) (l : 1/8 ≤ u) (h : u ≤ 17/128)
    (v : moment u s ≤ T) (a : 135*s ≤ x)
    (b : u*(120+240*u)*s+240*(1/4-u)*T ≤ u*x) : 540*u ≤ x := by
  by_cases z : 4*u ≤ s
  · linarith only [a,z]
  have j : 240*(1/4-u)/2 ≤ u*(120+240*u) := by
    linarith only [l,sq_nonneg u]
  have e := replace_line (first_eighth p l h) (by linarith only [z,h]) v
    (by linarith only [h]) j b
  unfold moment at e
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith only [l])
  linarith only [e,mul_nonneg (sq_nonneg (8*u-1)) (show 0 ≤ 44*u+7 by linarith only [l])]

end Frankl.PairClosure
