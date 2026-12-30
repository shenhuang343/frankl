module

public import Frankl.PairCharges

/-!
# A sufficient pair test on the other coordinates alone
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

structure Recipe (V : Finset α) (A : CubeFamily α) (f : α → ℝ) : Prop where
  fit : A ⊆ V.powerset
  minimum : ∀ i ∈ V, 135 ≤ f i
  maximum : ∀ i ∈ V, f i ≤ 180
  principal : ∀ {D}, A ⊆ D → Cut V D → 540*(1-QuarterFC.level V D) ≤ cash V D f
  other : ∀ {i}, i ∈ V → ∀ {D}, face₁ i (V.erase i) A ⊆ D → Cut (V.erase i) D →
    let u := 1-QuarterFC.level (V.erase i) D
    u ≤ 1/3 ∧ (3+u)*f i ≤ 540*(1-u)+cash (V.erase i) D f

lemma lower_sum (a : Cut V A) (l : ∀ i ∈ V, L ≤ f i) : L*rim V A ≤ cash V A f := by
  rw [← entries,mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (l i hi) (positive a.fit a.rises hi)

lemma sum_positive (a : Cut V A) (l : ∀ i ∈ V, 135 ≤ f i) : 0 ≤ cash V A f :=
  cash_nonneg a.fit a.rises (fun i hi => by linarith only [l i hi])

lemma low_case (l : 0 ≤ x) (h : x ≤ y) (k : x ≤ z) (v : x ≤ 1/2)
    (b : 135 ≤ w) (p : Admissible (1-x) r) :
    0 ≤ (w-540)*x+w*y+w*z+135*r := by
  have a := p.reflect.unit (by linarith only [v])
  linarith only [a,l,mul_nonneg (sub_nonneg.mpr b) l,
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr k),h,k]

lemma half_estimate (p : Admissible x r) (a : u ≤ x) (b : x ≤ 1/2) (g : u ≤ 1/3) :
    3*u/2 ≤ r := by
  rcases le_total x (1/3) with h|h
  · linarith only [p.small h,p.unit (by linarith only [b]),a]
  linarith only [p.plate (by linarith only [h]) (by linarith only [b]),g]

lemma high_case (a : 1/2 ≤ x) (b : x ≤ y) (c : x ≤ z)
    (d : y ≤ 1-u) (e : z ≤ 1-u) (f : 0 ≤ u) (g : u ≤ 1/3)
    (l : 135 ≤ w) (h : w ≤ 180)
    (p : Admissible (1-x) r) (q : Admissible (1-y) m)
    (o : Admissible (1-z) t) (v : Admissible u s) :
    (3+u)*w ≤ 540*(1-u)+(w-540)*x+w*y+w*z+135*(r+m+t+s) := by
  have r₀ := half_estimate p (by linarith only [b,d]) (by linarith only [a]) g
  have r₁ := half_estimate q (by linarith only [d]) (by linarith only [a,b]) g
  have r₂ := half_estimate o (by linarith only [e]) (by linarith only [a,c]) g
  have r₃ := v.small (by linarith only [g])
  have w₀ : 0 ≤ w := by linarith only [l]
  have w₁ := mul_nonneg (show 0 ≤ 540-3*w by linarith only [h])
    (show 0 ≤ 1-u-x by linarith only [d,b])
  linarith only [r₀,r₁,r₂,r₃,b,c,d,e,f,w₁,
    mul_nonneg w₀ (sub_nonneg.mpr b),mul_nonneg w₀ (sub_nonneg.mpr c),
    mul_nonneg f (sub_nonneg.mpr h)]

end Frankl.PairLimit
