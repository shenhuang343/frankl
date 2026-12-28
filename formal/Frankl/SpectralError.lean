module

public import Frankl.DegreeCorrection

/-!
# A negative quadratic form from a gap and a residual estimate
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


omit [DecidableEq α]
variable {M : α → α → ℝ} {f g w y v : α → ℝ} {D c t : ℝ}

noncomputable def productSum (V : Finset α) (f g : α → ℝ) : ℝ :=
  ∑ i ∈ V, f i * g i

noncomputable def applyTo (V : Finset α) (M : α → α → ℝ) (g : α → ℝ) (i : α) :=
  ∑ j ∈ V, M i j * g j

noncomputable def residual (V : Finset α) (M : α → α → ℝ) (D : ℝ) (g : α → ℝ) (i : α) :=
  applyTo V M g i - D * g i

noncomputable def quadratic (V : Finset α) (M : α → α → ℝ) (D : ℝ) (g : α → ℝ) :=
  productSum V g (residual V M D g)

def SelfAdjointOn (V : Finset α) (M : α → α → ℝ) : Prop :=
  ∀ i ∈ V, ∀ j ∈ V, M i j = M j i

def HasGap (V : Finset α) (M : α → α → ℝ) (D c : ℝ) (v : α → ℝ) : Prop :=
  ∀ y, productSum V y v = 0 → quadratic V M D y ≤ -(c*squares y V)

lemma pair_diag (f : α → ℝ) (V : Finset α) : productSum V f f = squares f V := by
  simp only [productSum,squares,pow_two]

lemma quad_sub (V : Finset α) (M : α → α → ℝ) (D : ℝ) (g : α → ℝ) :
    quadratic V M D g = productSum V g (applyTo V M g) - D*squares g V := by
  unfold quadratic productSum residual squares
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

lemma sym_pair (p : SelfAdjointOn V M) (D : ℝ) (f g : α → ℝ) :
    productSum V f (residual V M D g) = productSum V g (residual V M D f) := by
  have a : productSum V f (applyTo V M g) = productSum V g (applyTo V M f) := by
    simp only [productSum,applyTo,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [p i hi j hj]
    ring
  simp only [productSum,residual,mul_sub,sum_sub_distrib] at a ⊢
  rw [a]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

lemma residual_line (V : Finset α) (M : α → α → ℝ) (D t : ℝ) (v y : α → ℝ) (i : α) :
    residual V M D (fun j => t*v j+y j) i =
      t*residual V M D v i + residual V M D y i := by
  have a : applyTo V M (fun j => t*v j+y j) i =
      t*applyTo V M v i + applyTo V M y i := by
    simp only [applyTo,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  unfold residual
  rw [a]
  ring

lemma quadratic_line (p : SelfAdjointOn V M) (D t : ℝ) (v y : α → ℝ) :
    quadratic V M D (fun i => t*v i+y i) =
      t^2*quadratic V M D v + 2*t*productSum V y (residual V M D v)+quadratic V M D y := by
  have u : quadratic V M D (fun i => t*v i+y i) =
      t^2*quadratic V M D v + t*productSum V y (residual V M D v) +
      t*productSum V v (residual V M D y)+quadratic V M D y := by
    simp only [quadratic,productSum,residual_line,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [u,sym_pair p D v y]
  ring

lemma cross_square (V : Finset α) (f g : α → ℝ) (c t : ℝ) :
    2*c*t*productSum V f g ≤ c^2*squares f V + t^2*squares g V := by
  simp only [productSum,squares,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [sq_nonneg (c*f i-t*g i)]

lemma spectral_line (p : SelfAdjointOn V M) (b : 0 < c) (a : HasGap V M D c v)
    (y : α → ℝ) (g : productSum V y v = 0) (t : ℝ) :
    c*quadratic V M D (fun i => t*v i+y i) ≤
      t^2*(c*quadratic V M D v+squares (residual V M D v) V) := by
  rw [quadratic_line p]
  linarith only [mul_le_mul_of_nonneg_left (a y g) b.le,
    cross_square V y (residual V M D v) c t]



lemma negative_of_gap (p : SelfAdjointOn V M) (b : 0 < c) (a : HasGap V M D c v)
    (j : 0 < squares v V) (h : c*quadratic V M D v + squares (residual V M D v) V < 0)
    (x : 0 < squares f V) : quadratic V M D f < 0 := by
  by_cases z : productSum V f v = 0
  · exact lt_of_le_of_lt (a f z) (neg_neg_of_pos (mul_pos b x))
  let t := productSum V f v / squares v V
  let y (i : α) := f i-t*v i
  have g : productSum V y v = 0 := by
    unfold productSum y
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    change productSum V f v - t*productSum V v v = 0
    rw [pair_diag,show t*squares v V = productSum V f v from div_mul_cancel₀ _ j.ne',sub_self]
  have e := spectral_line p b a y g t
  rw [show (fun i => t*v i+y i) = f by funext i;unfold y;ring] at e
  exact neg_of_mul_neg_right (e.trans_lt
    (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (div_ne_zero z j.ne')) h)) b.le

lemma corrected_vector (V : Finset α) (M : α → α → ℝ) (D : ℝ) (w : α → ℝ) :
    (fun i => D*w i + residual V M D w i) = applyTo V M w := by
  funext i
  rw [residual,add_sub_cancel]

lemma next_quadratic (p : SelfAdjointOn V M) (D : ℝ) (w : α → ℝ) :
    let e := residual V M D w
    quadratic V M D (applyTo V M w) =
      D^2*quadratic V M D w+D*squares e V+productSum V e (applyTo V M e) := by
  dsimp only
  have g := quadratic_line p D D w (residual V M D w)
  rw [corrected_vector,pair_diag,quad_sub V M D (residual V M D w)] at g
  linarith only [g]

lemma next_residual (V : Finset α) (M : α → α → ℝ) (D : ℝ) (w : α → ℝ) :
    residual V M D (applyTo V M w) = applyTo V M (residual V M D w) := by
  funext i
  rw [← corrected_vector V M D w,residual_line]
  unfold residual
  ring

theorem negative_form (p : SelfAdjointOn V M) (b : 0 < c)
    (a : HasGap V M D c (applyTo V M w)) (j : 0 < squares (applyTo V M w) V)
    (h : let e := residual V M D w
         c*(D^2*quadratic V M D w + D*squares e V + productSum V e (applyTo V M e)) +
           squares (applyTo V M e) V < 0)
    (x : 0 < squares f V) : quadratic V M D f < 0 := by
  apply negative_of_gap p b a j _ x
  rw [next_quadratic p,next_residual]
  exact h


end Frankl.DegreeBound
