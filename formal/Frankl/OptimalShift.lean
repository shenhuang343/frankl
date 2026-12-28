module

public import Frankl.DegreeShift

/-!
# A sharp parameter for two adjacent weights and the resulting average degree
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ} {x y z : ℝ}

noncomputable def room (r a h : ℕ) (z : ℝ) :=
  (a:ℝ)*(a+1) - (r*a+h:ℝ)*z - (r+1:ℝ)*z^2

noncomputable def root (r a h : ℕ) :=
  (Real.sqrt ((r*a+h:ℝ)^2+4*(r+1:ℝ)*a*(a+1:ℝ))-(r*a+h:ℝ))/(2*(r+1:ℝ))

lemma root_spec (r a h : ℕ) : 0 ≤ root r a h ∧ room r a h (root r a h) = 0 := by
  unfold room root
  have k : (r*a+h:ℝ)^2 ≤ (r*a+h:ℝ)^2+4*(r+1:ℝ)*a*(a+1:ℝ) :=
    le_add_of_nonneg_right (by positivity)
  have g := Real.sqrt_le_sqrt k
  rw [Real.sqrt_sq (by positivity)] at g
  refine ⟨div_nonneg (sub_nonneg.mpr g) (by positivity),?_⟩
  have m := Real.sq_sqrt ((sq_nonneg _).trans k)
  generalize Real.sqrt _ = t at m ⊢
  field_simp
  linarith only [m]

noncomputable def mass (r a h : ℕ) (z : ℝ) :=
  (r:ℝ)*(a+z) + ((r:ℝ)-h)

noncomputable def meanBound (r a h : ℕ) (z : ℝ) :=
  (a:ℝ) + h*(a+z)/mass r a h z

lemma mass_pos (s : h < r) (v : 0 ≤ z) : 0 < mass r a h z :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (by positivity))
    (sub_pos.mpr (by exact_mod_cast s))

lemma return_pos (s : h < r) (u : (a:ℝ) ≤ x) (m : 1 ≤ x) :
    0 < returnRate r a h x := by
  have t : (h:ℝ) < r := by exact_mod_cast s
  have b : 0 < bonus r a h x :=
    add_pos_of_pos_of_nonneg (den_pos (show 0 < r by omega))
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr t.le)) (sub_nonneg.mpr u))
  have p : (h:ℝ)*(h+1:ℝ) ≤ (r+1:ℝ)*r := by
    rw [mul_comm (h:ℝ)]
    exact mul_le_mul (by linarith only [t]) t.le (by positivity) (by positivity)
  have q : 1 ≤ x^2 := one_le_pow₀ m
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr
    (p.trans (le_mul_of_one_le_right (by positivity) q))) (mul_pos (by positivity) b)

lemma difference (e : 2^r-1=r*a+h) (x z : ℝ) :
    (r+1:ℝ)*debit r a h x * mass r a h z -
      (a*mass r a h z+h*(a+z)) * returnRate r a h x =
        h*((r:ℝ)-h)*((r+1:ℝ)*(x-(a+z))^2 + room r a h z) := by
  simp only [debit,mass,returnRate,flat,bonus,den_formula e,room]
  ring

lemma comparison (e : 2^r-1=r*a+h) (s : h < r) (v : 0 ≤ z)
    (x : ℝ) :
    ((r+1:ℝ)*debit r a h x - meanBound r a h z*returnRate r a h x) * mass r a h z =
      h*((r:ℝ)-h)*((r+1:ℝ)*(x-(a+z))^2 + room r a h z) := by
  rw [← difference e x z,meanBound,sub_mul,mul_right_comm _ (returnRate r a h x) (mass r a h z),
    add_mul _ _ (mass r a h z),div_mul_cancel₀ _ (mass_pos s v).ne']



lemma least_threshold (e : 2^r-1=r*a+h) (s : h < r) (x : ℝ) :
    meanBound r a h (root r a h)*returnRate r a h x ≤ (r+1:ℝ)*debit r a h x := by
  have w := root_spec r a h
  have u := comparison e s w.1 x
  rw [w.2,add_zero] at u
  have b : 0 < (r:ℝ)-h := sub_pos.mpr (by exact_mod_cast s)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (ge_trans u.ge (by positivity)) (mass_pos s w.1))

lemma sharp (e : 2^r-1=r*a+h) (s : h < r) :
    meanBound r a h (root r a h)*returnRate r a h (a+root r a h) =
      (r+1:ℝ)*debit r a h (a+root r a h) := by
  obtain ⟨v,f⟩ := root_spec r a h
  have g := comparison e s v (a+root r a h)
  rw [f,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,mul_zero] at g
  exact (sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right (mass_pos s v).ne')).symm

lemma improvement (e : 2^r-1=r*a+h) (s : h < r) (t : 0 < h) (v : 0 ≤ z) :
    meanBound r a h z < den r / r := by
  have m := mass_pos (a:=a) s v
  have g : (0:ℝ) < h := by exact_mod_cast t
  have n : (h:ℝ) < r := by exact_mod_cast s
  rw [lt_div_iff₀ (g.trans n),den_formula e]
  apply lt_of_mul_lt_mul_right _ m.le
  rw [meanBound,mul_right_comm _ (r:ℝ) (mass r a h z),add_mul _ _ (mass r a h z),
    div_mul_cancel₀ _ m.ne']
  unfold mass
  linarith only [mul_pos g (sub_pos.mpr n)]

theorem optimized (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P r) (z : 4 ≤ r) (E : 2^r-1=r*a+h) (w : h < r)
    (g : #V*meanBound r a h (root r a h) ≤ #P*(r+1:ℝ)) :
    FC V P := by
  have j : 3 ≤ a := by
    have t := FactorCosts.growth z
    by_contra! b
    have k := Nat.mul_le_mul_left r (show a ≤ 2 by omega)
    omega
  have x : (a:ℝ) ≤ a+root r a h := le_add_of_nonneg_right (root_spec r a h).1
  have b : (3:ℝ) ≤ a+root r a h := le_trans (by exact_mod_cast j) x
  refine average_degree v p l f (by omega) E w b x ?_
  have t := mul_le_mul_of_nonneg_right g (return_pos w x (by linarith only [b])).le
  rw [mul_assoc,sharp E w] at t
  apply le_of_mul_le_mul_left _ (show 0 < (r+1:ℝ) by positivity)
  linarith only [t]


end Frankl.DegreeBound
