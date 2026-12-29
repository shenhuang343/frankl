module

public import Frankl.RayleighPrice

/-!
# An allowance for the fourth point of a short minimum on four points
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def shortLimit (x a b c : ℝ) :=
  min ((1527/1000*(a+b)+c)^2+3/14*x^2)
    (a^2+b^2+c^2+14/3*(a*b+a*c+b*c))

lemma fourth_charge {w d x t v : ℝ} (b : 0 < w) (s : 0 ≤ x) (m : x ≤ d)
    (u : w ≤ 7*t) (h : 3/2*t ≤ 7*v) :
    3/14*x^2 ≤ 7*v*(d^2/w) := by
  rw [← mul_div_assoc,le_div_iff₀ b]
  have j : 3/14*w ≤ 7*v := by linarith only [u,h]
  have a := mul_le_mul_of_nonneg_right j (sq_nonneg d)
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s m 2) b.le
  linarith only [a,e]

lemma short_fee {A B C a b c v w z : ℝ} (p : 0 < v) (q : 0 < w) (r : 0 < z)
    (h : 7/3*(w+z) ≤ A) (i : 7/3*(v+z) ≤ B) (j : 7/3*(v+w) ≤ C) :
    14/3*(a*b+a*c+b*c) ≤ A*(a^2/v)+B*(b^2/w)+C*(c^2/z) := by
  have t := mul_le_mul_of_nonneg_right h (div_nonneg (sq_nonneg a) p.le)
  have u := mul_le_mul_of_nonneg_right i (div_nonneg (sq_nonneg b) q.le)
  have e := mul_le_mul_of_nonneg_right j (div_nonneg (sq_nonneg c) r.le)
  linarith only [t,u,e,
    pair_fee (A:=7/3) (B:=7/3) (t:=7/3) a b p q (by norm_num) (by norm_num),
    pair_fee (A:=7/3) (B:=7/3) (t:=7/3) a c p r (by norm_num) (by norm_num),
    pair_fee (A:=7/3) (B:=7/3) (t:=7/3) b c q r (by norm_num) (by norm_num)]

lemma tiny_choice {w a b c u : ℝ} (q : 0 < b) (r : 0 < c)
    (g : 7*(a+b) < w) (h : u < a)
    (t : 7/3*(a+b-a+c) ≤ 7*u ∨ w+(c+(a+b))-a ≤ 7*u) :
    7/3*(b+c) ≤ 7*u := by
  rcases t with k|k <;> linarith only [q,r,g,h,k]



variable {y : α → ℝ} {x : ℝ} {a b t : α}

lemma short_bound (u : #X = 4) (w : 0 ≤ y) (g : ∀ i ∈ X, 0 < y i)
    (p : ∀ i ∈ X, rate y (X.erase i) < y i) (f : Core y X Y j)
    (s : #Y=2) (ab : a ≠ b) (m : Y={a,b}) (tx : t ∈ X) (S : X.erase t = insert j Y)
    (l : 0 ≤ x) (c : α → ℝ) (cl : ∀ i ∈ X, x ≤ c i) :
    shortLimit x (c a) (c b) (c j) ≤ (∑ i ∈ X, costAt 3 y c X i)+
      ((c a)^2+(c b)^2+(c j)^2) := by
  have h (z : α → ℝ) : ∑ i ∈ Y, z i = z a+z b := by rw [m,sum_pair ab]
  have k (z : α → ℝ) : ∑ i ∈ X, z i = z t+(z j+(z a+z b)) := by
    rw [← add_sum_erase X z tx,S,sum_insert f.outside,h]
  have a' : a ∈ Y := by rw [m];simp
  have b' : b ∈ Y := by rw [m];simp
  have ax := f.inside a'
  have bx := f.inside b'
  have D := f.last_point u s w tx S
  rw [h] at D
  rw [k]
  rcases le_or_gt (y t) (7*(y a+y b)) with W|W
  · apply le_trans (min_le_left ..)
    have e := f.square (r:=3) (a:=1527/1000) u (by omega) g c (by rw [s];norm_num [den])
    rw [h,sum_insert f.outside,h] at e
    have L := fourth_charge (g t tx) l (cl t tx) W D
    have J : 3/14*x^2 ≤ costAt 3 y c X t := by
      simpa only [costAt,show den 3=7 by norm_num [den]] using L
    unfold paid at e
    linarith only [J,e]
  apply le_trans (min_le_right ..)
  have A := f.first_two u s a'
  have B := f.first_two u s b'
  have C := f.cost_three s
  rw [h,k] at A B
  rw [h] at C
  rw [add_comm (y a) (y b)] at B
  have L := short_fee (a:=c a) (b:=c b) (c:=c j) (g a ax) (g b bx) (g j f.center)
    (tiny_choice (g b bx) (g j f.center) W (p a ax) A)
    (tiny_choice (g a ax) (g j f.center) (by rwa [add_comm (y b) (y a)]) (p b bx) B) C.ge
  have P := cost_nonneg w 3 c X t
  simp only [costAt,show den 3=7 by norm_num [den]] at P ⊢
  linarith only [L,P]


end Frankl.FourLevels
