module

public import Frankl.PetalSquare

/-!
# Exponential size gain when the minimizing subset loses points
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {s r h : ℕ} {x z : ℝ}

/-- A size loss h allows an increase of at least 4h/3 on s unit weights. -/
def Gain (s h : ℕ) :=
  (3*(s:ℝ)+4*h)^2 * den s ≤ (3*(s:ℝ))^2 * den (s+h)

lemma Gain.next (g : Gain s h) (b : 10 ≤ 3*s+4*h) : Gain s (h+1) := by
  have p : (10:ℝ) ≤ 3*s+4*h := by exact_mod_cast b
  have z : (3*(s:ℝ)+4*(↑h+1))^2 ≤ 2*(3*(s:ℝ)+4*h)^2 := by
    nlinarith only [p,sq_nonneg (3*(s:ℝ)+4*h-10)]
  have w : 2*den (s+h) ≤ den (s+(h+1)) := by
    rw [← Nat.add_assoc,den,den,pow_succ]
    linarith
  unfold Gain
  push_cast
  refine (mul_le_mul_of_nonneg_right z
    (show 0 ≤ den s from sub_nonneg.mpr (one_le_pow₀ (by norm_num)))).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left w (sq_nonneg _)

lemma first_gain (a : 3 ≤ s) : Gain s 1 := by
  rcases eq_or_lt_of_le a with e|b
  · subst s
    norm_num [Gain,den]
  have u : (4:ℝ) ≤ s := by exact_mod_cast (show 4 ≤ s by omega)
  have p : (3*(s:ℝ)+4*1)^2 ≤ 2*(3*(s:ℝ))^2 := by
    nlinarith only [u,sq_nonneg ((s:ℝ)-4)]
  have q : 2*den s ≤ den (s+1) := by
    rw [den,den,pow_succ]
    linarith
  unfold Gain
  rw [Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right p (den_pos (show 0 < s by omega)).le).trans ?_
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left q (sq_nonneg _)

lemma generic_gain (a : 2 ≤ s) (b : s ≠ 2 ∨ h = 0 ∨ 3 ≤ h) : Gain s h := by
  by_cases t : h = 0
  · subst h
    simp [Gain]
  by_cases z : s = 2
  · subst s
    have g : 3 ≤ h := by omega
    induction h, g using Nat.le_induction with
    | base => norm_num [Gain,den]
    | succ h w ih => exact (ih (by omega) (by omega)).next (by omega)
  have g : 1 ≤ h := by omega
  induction h, g using Nat.le_induction with
  | base => exact first_gain (by omega)
  | succ h w ih => exact (ih (by omega) (by omega)).next (by omega)

lemma amplification (a : 2 ≤ s) (b : s ≠ 2 ∨ h = 0 ∨ 3 ≤ h) :
    ∃ u : ℝ, 1 ≤ u ∧ u^2 * den s ≤ den (s+h) ∧ h*(4/3:ℝ) ≤ (u-1)*s := by
  have p : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have f := generic_gain a b
  unfold Gain at f
  refine ⟨(3*(s:ℝ)+4*h)/(3*s),?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) h]
  · rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (den _)]
    exact f
  field_simp
  linarith



variable {y c : α → ℝ}

lemma Core.ordinary (f : Core y X Y j) (u : #X = r+1) (sr : 2 ≤ #X)
    (w : 0 ≤ y) (b : ∀ i ∈ X, 0 < y i) (v : Range c X)
    (s : 2 ≤ #Y) (h : #Y ≠ 2 ∨ r-#Y = 0 ∨ 3 ≤ r-#Y) :
    cross c X ≤ ∑ i ∈ X, costAt r y c X i := by
  obtain ⟨d,e⟩ := f.outside_count u
  obtain ⟨a,p,g,l⟩ := amplification s h
  rw [Nat.add_sub_of_le d] at g
  refine f.global u sr w b g (le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  apply pow_le_pow_left₀ ((Nat.cast_nonneg _).trans (totals v Subset.rfl).1)
  have k := (totals v (sdiff_subset : X \ insert j Y ⊆ X)).2
  rw [e] at k
  have t := k.trans (l.trans (mul_le_mul_of_nonneg_left (totals v f.inside).1 (sub_nonneg.mpr p)))
  have z := sum_sdiff (insert_subset f.center f.inside) (f:=c)
  rw [sum_insert f.outside] at z
  linarith only [t,z]

lemma fifth_size {A B C : ℝ} (a : 2 ≤ A) (b : 1 ≤ B) (c : B ≤ 4/3)
    (d : 0 ≤ C) (e : C ≤ 8/3) :
    (C+(B+A))^2 ≤ ((20/9)*A+B)^2 + C^2/2 := by
  have q : (C+(B+A))^2-C^2/2 ≤ (8/3+(B+A))^2-(8/3)^2/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ (8/3+C)/2 + 2*(B+A) by linarith only [a,b,d])]
  nlinarith only [q,a,c,sq_nonneg (A-2),mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ B by linarith)]

lemma Core.five (f : Core y X Y j) (u : #X = 4+1) (w : 0 ≤ y)
    (b : ∀ i ∈ X, 0 < y i) (v : Range c X) (s : #Y = 2) :
    cross c X ≤ ∑ i ∈ X, costAt 4 y c X i := by
  refine f.global u (by omega) w b (a:=20/9) (by norm_num [s,den]) ?_
  let Z := X \ insert j Y
  have e : #Z = 2 := by unfold Z;rw [(f.outside_count u).2,s]
  obtain ⟨r,t⟩ := totals v (sdiff_subset : Z ⊆ X)
  have k := (totals v f.inside).1
  have co := cauchy (fun _ => 1) c (y:=fun _ => 1) (X:=Z) (by simp)
  simp only [one_pow,one_mul,div_one,sum_const,nsmul_eq_mul,mul_one,e,Nat.cast_ofNat] at co
  rw [e] at r t
  rw [s] at k
  have a := fifth_size (by simpa using k : (2:ℝ) ≤ ∑ i ∈ Y, c i) (v j f.center).1 (v j f.center).2
    ((Nat.cast_nonneg _).trans r) (by norm_num at t;linarith only [t])
  have z := sum_sdiff (insert_subset f.center f.inside) (f:=c)
  rw [sum_insert f.outside] at z
  rw [← z]
  refine a.trans (add_le_add le_rfl ?_)
  change (∑ i ∈ Z, c i)^2/2 ≤ ∑ i ∈ Z, c i^2
  linarith only [co]


end Frankl.DegreeBound
