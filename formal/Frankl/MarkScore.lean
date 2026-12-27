module

public import Frankl.Moments
public import Frankl.Window

/-!
# Output scores in the column bound

The resampling entropy inequality is a hypothesis. The algebra here
combines it with the Gibbs inequalities and the hidden-label cost.
The penalty estimates apply pointwise to any cross union below the
common union.
-/

@[expose] public section
noncomputable section
namespace Frankl.MarkScore
open Finset

lemma comparison {B D J L N g w z R W V F T S E H : ℝ}
    (hb : 0 ≤ B) (hz : 0 ≤ z)
    (input : D = N + R) (cost : J ≤ -R)
    (resample : B*W+V ≤ g*(L-D)+(1+B+w)*D+z*J)
    (left : F+N+1-E ≤ W) (right : T+N+1-H ≤ V)
    (score : S ≤ B*F+T) :
    1+B+S ≤ g*L+(w-g)*N+B*E+H+(1+B+w-g-z)*R := by
  rw [input] at resample
  linarith only [resample,mul_le_mul_of_nonneg_left cost hz,
    mul_le_mul_of_nonneg_left left hb,right,score]

lemma affine_log {g w L x x₀ x₁ L₀ L₁ : ℝ}
    (hl : L₀ ≤ L) (hh : L ≤ L₁) (hx : x₀ ≤ x) (hy : x ≤ x₁) :
    g*L + (w-g)*x ≤ max (g*L₀) (g*L₁) + max ((w-g)*x₀) ((w-g)*x₁) := by
  apply add_le_add
  · rcases le_total g 0 with h|h
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hl h)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hh h)
  · rcases le_total (w-g) 0 with h|h
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hx h)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hy h)

lemma quad_monotone {x y a k : ℝ} (hk : 0 ≤ k) (ha : 2*k ≤ a)
    (h : x ≤ y) (hy : y ≤ 1) :
    a*x-k*x^2 ≤ a*y-k*y^2 := by
  have h₁ : k*(x+y) ≤ a := by
    linarith only [ha,mul_le_mul_of_nonneg_left (show x+y ≤ 2 by linarith) hk]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁)]

lemma quad_lattice {ι : Type*} [Lattice ι] (s : ι → ℝ) {c a k : ℝ}
    (hk : 0 ≤ k) (ha : 2*k ≤ a)
    (hm : Monotone s) (hu : ∀ i, s i ≤ 1)
    (ht : ∀ x y, s (x ⊔ y) + s (x ⊓ y) = s x + s y) :
    Monotone (fun x => c+a*s x-k*(s x)^2) ∧
    Finite.submodular (fun x => c+a*s x-k*(s x)^2) := by
  constructor
  · intro x y h
    linarith only [quad_monotone hk ha (hm h) (hu y)]
  · intro x y
    have h := mul_nonneg hk (mul_nonneg (sub_nonneg.mpr (hm (le_sup_left (a := x) (b := y))))
      (sub_nonneg.mpr (hm (le_sup_right (a := x) (b := y)))))
    have hx : s (x ⊓ y) = s x+s y-s (x ⊔ y) := by linarith only [ht x y]
    dsimp only
    rw [hx]
    linarith only [h]

theorem hinge {x y z : ℝ} (h : z ≤ x+y) (t : ℝ) :
    max 0 (z-t) ≤ (max 0 (2*x-t) + max 0 (2*y-t)) / 2 := by
  refine max_le ?_ ?_
  · exact div_nonneg (add_nonneg (le_max_left ..) (le_max_left ..)) (by norm_num)
  · linarith only [h, le_max_right 0 (2*x-t), le_max_right 0 (2*y-t)]

theorem square {x y z : ℝ} (h : z ≤ x+y) (t : ℝ) :
    (max 0 (z-t))^2 ≤ (x+y-t)^2 := by
  rcases le_total (z-t) 0 with hs|hs
  · rw [max_eq_left hs,zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_right hs]
    gcongr

lemma centered {x y z p W : ℝ} (hu : z ≤ W) (hs : W ≤ x+y) (hp : p < 1) :
    (max 0 ((z-p)/(1-p)-p/(1-p)))^2 ≤ ((x-p)/(1-p)+(y-p)/(1-p))^2 := by
  have h : (z-p)/(1-p)-p/(1-p) ≤ (x-p)/(1-p)+(y-p)/(1-p) := by
    rw [← sub_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  simpa only [sub_zero] using square h 0

theorem pair_square {Ω : Type*} [Fintype Ω] (u S : Ω → ℝ)
    (h : ∑ i, u i = 1) (p t : ℝ) (hp : ∑ i, u i*S i = p) :
    (∑ i, ∑ j, u i*u j*(S i+S j-t)^2) =
      2*(∑ i, u i*(S i)^2)+2*p^2-4*t*p+t^2 := by
  have aux (i j : Ω) :
      u i*u j*(S i+S j-t)^2 =
        u i*S i^2*u j + u i*(u j*S j^2) + 2*(u i*S i)*(u j*S j)
          - 2*t*(u i*S i)*u j - 2*t*u i*(u j*S j) + t^2*u i*u j := by ring
  simp only [aux,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,h,hp]
  ring

lemma concave_quadratic {p q x t a b c : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : t ≤ 1) (hx : x = (1-t)*p+t*q) :
    (1-t)*(c+b*p-a*p^2)+t*(c+b*q-a*q^2) ≤ c+b*x-a*x^2 := by
  rw [hx]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ha ht) (sub_nonneg.mpr hu)) (sq_nonneg (q-p))]

end Frankl.MarkScore
