module

public import Frankl.PairGradient

/-!
# Costs for the two fixed marks and for a remaining mark
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}

theorem core_bill (l : 0 ≤ h) (u : h ≤ 1/8) (e : curve h ≤ 5/4*s+T)
    (a : 18*s ≤ x) (b : (18+16*h)*s+16*T ≤ x) : 66*h ≤ x := by
  rw [small l u] at e
  unfold start at e
  rcases le_total s (4*h) with v|v
  · linarith only [e,b,mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  linarith only [l,a,v]

lemma rim_profile (a : A ⊆ V.powerset) (s : Rising V A) :
    Admissible (1-QuarterFC.level V A) (rim V A) := by
  have m : (0:ℝ) < 2^#V := by positivity
  exact from_mark a s (by rw [QuarterFC.level,sub_mul,one_mul,div_mul_cancel₀ _ m.ne'])
    (div_mul_cancel₀ _ m.ne')

lemma part_price (p : Admissible u s) (l : 0 ≤ u) (h : u ≤ 1/4)
    (q : w ≤ 22 - 16*u) : (3+u)*w ≤ 66*(1-u) + 18*s := by
  have v := mul_le_mul_of_nonneg_left q (show 0 ≤ 3+u by linarith only [l])
  rcases p.shoulder h with a|a
  · linarith only [a,v,l,sq_nonneg u]
  linarith only [a,v,mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 9/2-4*u by linarith only [h])]

lemma expense_low (a : 0 ≤ x) (b : x ≤ y) (c : x ≤ z)
    (d : x ≤ 1/2) (l : 18 ≤ w)
    (p : Admissible (1-x) r) :
    0 ≤ (w-66)*x+w*y+w*z+18*r := by
  have v := p.reflect.unit (by linarith only [d])
  linarith only [v,a,mul_nonneg (sub_nonneg.mpr l) a,
    mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr b),
    mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr c),b,c]

lemma expense_high (a : 1/2 ≤ x) (b : x ≤ y) (c : x ≤ z)
    (d : y ≤ 1-u) (e : z ≤ 1-u) (f : 0 ≤ u) (g : u ≤ 1/4)
    (l : 18 ≤ w) (h : w ≤ 22)
    (p : Admissible (1-x) r) (q : Admissible (1-y) m)
    (o : Admissible (1-z) t) (v : Admissible u s) :
    (3+u)*w ≤ 66*(1-u)+(w-66)*x+w*y+w*z+18*(r+m+t+s) := by
  have r₀ := p.unit (by linarith only [a])
  have r₁ := q.unit (by linarith only [a,b])
  have r₂ := o.unit (by linarith only [a,c])
  have r₃ := v.small (by linarith only [g])
  have w₀ : 0 ≤ w := by linarith only [l]
  have w₁ := mul_nonneg (show 0 ≤ 66-3*w by linarith only [h])
    (show 0 ≤ 1-u-x by linarith only [d,b])
  linarith only [r₀,r₁,r₂,r₃,b,c,d,e,f,w₁,
    mul_nonneg w₀ (sub_nonneg.mpr b),mul_nonneg w₀ (sub_nonneg.mpr c),
    mul_nonneg f (sub_nonneg.mpr h)]

end Frankl.PairFC
