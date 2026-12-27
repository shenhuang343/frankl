module

public import Frankl.Information
public import Mathlib.Tactic.NormNum

/-!
# A projected second moment for weighted private coordinates

A symmetric centered projection kernel P reproduces the centered
absence indicators b on a finite probability space. W(x,y) is the
total charge on coordinates occupied in exactly one of the rows.
The existence and dimension of the projection are used as hypotheses.
-/

@[expose] public section
noncomputable section
namespace Frankl.BlockTrace
open Finset Real

variable {I J : Type*} [Fintype I] [Fintype J]

def E (p : I → ℝ) (f : I → I → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * p y * f x y

def part (w b : I → J → ℝ) (x y : I) : ℝ :=
  ∑ i, w x i * b y i

def W (w b : I → J → ℝ) (x y : I) : ℝ :=
  part w b x y + part w b y x

lemma switch (p : I → ℝ) (f : I → I → ℝ) :
    E p (fun x y => f y x) = E p f := by
  unfold E
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma add (p : I → ℝ) (f g : I → I → ℝ) :
    E p (fun x y => f x y + g x y) = E p f + E p g := by
  simp only [E,mul_add,sum_add_distrib]

lemma trace (p : I → ℝ) (P : I → I → ℝ)
    (proj : ∀ x z, ∑ y, p y * (P x y * P y z) = P x z)
    (symm : ∀ x y, P x y = P y x) :
    E p (fun x y => P x y ^ 2) = ∑ x, p x * P x x := by
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [← proj x x,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← symm x y]
  ring

lemma zero (p : I → ℝ) (P : I → I → ℝ)
    (center : ∀ x, ∑ y, p y * P x y = 0) :
    E p P = 0 := by
  simp only [E,mul_assoc,← mul_sum,center,mul_zero,sum_const_zero]

lemma row (p : I → ℝ) (P : I → I → ℝ) (w b : I → J → ℝ)
    (proj : ∀ x i, ∑ y, p y * (P x y * b y i) =
      b x i - ∑ y, p y * b y i)
    (private_charge : ∀ x i, w x i * b x i = 0) (x : I) :
    (∑ y, p x * p y * (P x y * part w b x y)) =
      - ∑ y, p x * p y * part w b x y := by
  unfold part
  simp only [mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))
      (f := fun y i => p x * p y * (w x i * b y i)), ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  calc
    _ = (p x * w x i) * ∑ y, p y * (P x y * b y i) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ = -(p x * w x i) * ∑ y, p y * b y i := by
        rw [proj]
        linarith only [congrArg (fun z => p x * z) (private_charge x i)]
    _ = _ := by
        rw [mul_sum,← sum_neg_distrib]
        exact sum_congr rfl fun _ _ => by ring

theorem price (p : I → ℝ) (P : I → I → ℝ) (w b : I → J → ℝ)
    (symm : ∀ x y, P x y = P y x)
    (proj : ∀ x i, ∑ y, p y * (P x y * b y i) =
      b x i - ∑ y, p y * b y i)
    (private_charge : ∀ x i, w x i * b x i = 0) :
    E p (fun x y => P x y * W w b x y) = - E p (W w b) := by
  have h : E p (fun x y => P x y * part w b x y) = - E p (part w b) := by
    unfold E
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => row p P w b proj private_charge x
  have k : E p (fun x y => P x y * part w b y x) =
      E p (fun x y => P x y * part w b x y) := by
    rw [← switch p (fun x y => P x y * part w b x y)]
    exact congrArg (E p) (funext fun x => funext fun y => by rw [symm x y])
  change E p (fun x y => P x y * (part w b x y + part w b y x)) =
    -E p (fun x y => part w b x y + part w b y x)
  simp only [mul_add,add,switch,k,h,neg_add]

theorem moment (p : I → ℝ) (F P : I → I → ℝ) {A r : ℝ}
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (hr : 0 < r)
    (mean : E p F = A) (ortho : E p P = 0)
    (cross : E p (fun x y => P x y * F x y) = -A)
    (norm : E p (fun x y => P x y ^ 2) ≤ r) :
    (r+1)*A^2 ≤ r * E p (fun x y => F x y ^ 2) := by
  have single (x y : I) : 0 ≤
      r^2 * (p x * p y * F x y ^ 2) + (r*A)^2 * (p x * p y) +
      A^2 * (p x * p y * P x y ^ 2) -
      (2*r^2*A) * (p x * p y * F x y) +
      (2*r*A) * (p x * p y * (P x y * F x y)) -
      (2*r*A^2) * (p x * p y * P x y) := by
    linarith only [mul_nonneg (mul_nonneg (hp x) (hp y))
      (sq_nonneg (r*F x y-r*A+A*P x y))]
  have h := sum_nonneg (s := univ) fun x _ => sum_nonneg (s := univ) fun y _ => single x y
  unfold E at *
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,ht,mul_one] at h
  rw [mean,cross,ortho] at h
  apply le_of_mul_le_mul_left _ hr
  linarith only [h,mul_le_mul_of_nonneg_left norm (sq_nonneg A)]


/-- A direct entropy split. The charges V are allowed to be fractional.
The residual mass U is charged a common price d. This version uses nats. -/
theorem split (V U p a : I → ℝ) {v u d : ℝ}
    (V0 : ∀ i, 0 ≤ V i) (U0 : ∀ i, 0 ≤ U i)
    (p0 : ∀ i, 0 < p i) (a0 : ∀ i, 0 < a i)
    (Vp : ∑ i, V i = v) (Up : ∑ i, U i = u)
    (pt : ∑ i, p i = 1) (at' : ∑ i, a i = 1)
    (cap : ∀ i, -log (a i) ≤ d) :
    -(∑ i, (V i + U i) * log (V i + U i)) ≤
      -v*log v - u*log u + d*u - ∑ i, V i * log (p i) := by
  have ext (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x*log x ≤ x*log (x+y) := by
    rcases hx.eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (log_le_log h (le_add_of_nonneg_right hy)) hx
  have h := Information.log_sum V0 (fun i => (p0 i).le) (fun i _ => p0 i)
  have k := Information.log_sum U0 (fun i => (a0 i).le) (fun i _ => a0 i)
  simp only [Information.term, Vp, Up, pt, at', log_one, sub_zero, mul_sub, sum_sub_distrib] at h k
  have hh (i : I) : V i * log (V i) + U i * log (U i) ≤
      (V i+U i) * log (V i+U i) := by
    have e := ext _ _ (U0 i) (V0 i)
    rw [add_comm (U i)] at e
    rw [add_mul]
    exact add_le_add (ext _ _ (V0 i) (U0 i)) e
  have H := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib] at H
  have e := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (cap i) (U0 i)
  simp only [mul_neg,sum_neg_distrib,← sum_mul,Up] at e
  linarith

theorem union_cost (p : I → ℝ) (F D : I → I → ℝ) {L A : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hf : ∀ x y, 0 ≤ F x y)
    (cap : ∀ x y, F x y + D x y ≤ L) (mean : E p F = A) :
    E p (fun x y => F x y ^ 2) + E p (fun x y => F x y * D x y) ≤ L*A := by
  rw [← mean, ← add]
  unfold E
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  linarith only [mul_le_mul_of_nonneg_left (cap x y)
    (mul_nonneg (mul_nonneg (hp x) (hp y)) (hf x y))]

omit [Fintype I] in
/-- On the lifted directions the two-sided annihilation
identity is what lets a lift of a vector replace the original vector. -/
theorem lift (B : (I → ℝ) → (I → ℝ) → ℝ)
    (sub₁ : ∀ u v w, B (u - v) w = B u w - B v w)
    (sub₂ : ∀ u v w, B u (v - w) = B u v - B u w)
    (symm : ∀ u v, B u v = B v u)
    {x y : I → ℝ} (ann : B (x - y) (x - y) = 0) :
    B x x = 2 * B x y - B y y := by
  rw [sub₁,sub₂,sub₂,symm y x] at ann
  linarith

end Frankl.BlockTrace
