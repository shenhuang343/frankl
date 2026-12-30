module

public import Frankl.PairMargins

/-!
# Pricing the remaining directions and covering the auxiliary test
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

noncomputable def ticket (x : ℝ) := max 144 (min 180 (185-160*x))

lemma limits (x : ℝ) : 144 ≤ ticket x ∧ ticket x ≤ 180 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

lemma descending (a : x ≤ y) : ticket y ≤ ticket x :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith only [a]))

lemma base_price (p : Admissible x s) (l : 0 ≤ x) (h : x ≤ 9/32) :
    (3+x)*ticket x ≤ 540*(1-x)+144*s := by
  rcases le_total x (1/32) with v|v
  · have e := mul_le_mul_of_nonneg_left (limits x).2
      (show 0 ≤ 3+x by linarith only [l])
    linarith only [e,fivefold p v]
  unfold ticket
  rw [min_eq_right (show 185-160*x ≤ 180 by linarith only [v])]
  rcases le_total x (1/4) with a|a
  · rw [max_eq_right (by linarith only [a])]
    rcases le_total x (1/16) with b|b
    · linarith only [step_three p v b,v,sq_nonneg (x-1/32)]
    rcases le_total x (1/8) with c|c
    · linarith only [step_two p b c,b,sq_nonneg x]
    linarith only [step_one p c a,a,sq_nonneg (x-1/4)]
  have e := above_quarter p a h
  rw [mul_max_of_nonneg _ _ (show 0 ≤ 3+x by linarith only [l]),max_le_iff]
  constructor
  · linarith only [e,h]
  linarith only [e,a,sq_nonneg (x-1/4)]

lemma low_cost (l : 0 ≤ x) (h : x ≤ y) (k : x ≤ z) (v : x ≤ 1/2)
    (b : 144 ≤ w) (p : Admissible (1-x) r) :
    0 ≤ (w-540)*x+w*y+w*z+144*r := by
  have a := p.reflect.unit (by linarith only [v])
  linarith only [a,l,mul_nonneg (sub_nonneg.mpr b) l,
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr k),h,k]

lemma above_half (p : Admissible x r) (a : u ≤ x) (b : x ≤ 1/2) (g : u ≤ 9/32) :
    3*u/2 ≤ r := by
  rcases le_total x (1/3) with h|h
  · linarith only [p.small h,p.unit (by linarith only [b]),a]
  linarith only [p.plate (by linarith only [h]) (by linarith only [b]),g]

lemma high_cost (a : 1/2 ≤ x) (b : x ≤ y) (c : x ≤ z)
    (d : y ≤ 1-u) (e : z ≤ 1-u) (f : 0 ≤ u) (g : u ≤ 9/32)
    (l : 144 ≤ w) (h : w ≤ 180)
    (p : Admissible (1-x) r) (q : Admissible (1-y) m)
    (o : Admissible (1-z) t) (v : Admissible u s) :
    (3+u)*w ≤ 540*(1-u)+(w-540)*x+w*y+w*z+144*(r+m+t+s) := by
  have r₀ := above_half p (by linarith only [b,d]) (by linarith only [a]) g
  have r₁ := above_half q (by linarith only [d]) (by linarith only [a,b]) g
  have r₂ := above_half o (by linarith only [e]) (by linarith only [a,c]) g
  have r₃ := v.small (by linarith only [g])
  have w₀ : 0 ≤ w := by linarith only [l]
  have w₁ := mul_nonneg (show 0 ≤ 540-3*w by linarith only [h])
    (show 0 ≤ 1-u-x by linarith only [d,b])
  linarith only [r₀,r₁,r₂,r₃,b,c,d,e,f,w₁,
    mul_nonneg w₀ (sub_nonneg.mpr b),mul_nonneg w₀ (sub_nonneg.mpr c),
    mul_nonneg f (sub_nonneg.mpr h)]

end Frankl.PairGrid
