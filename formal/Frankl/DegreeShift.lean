module

public import Frankl.RayleighPrice
public import Frankl.DegreeRemainder

/-!
# Two adjacent weights selected by the degrees
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ} {x : ℝ}

noncomputable def bit (P : CubeFamily α) (a : ℕ) (i : α) : ℝ :=
  if a < #(P.filter (i ∈ ·)) then 1 else 0

noncomputable def val (P : CubeFamily α) (a : ℕ) (x : ℝ) (i : α) :=
  x + bit P a i

lemma bit_range (P : CubeFamily α) (a : ℕ) (i : α) : 0 ≤ bit P a i ∧ bit P a i ≤ 1 := by
  unfold bit
  split <;> norm_num

lemma bit_count (P : CubeFamily α) (a : ℕ) (X : Finset α) :
    ∃ m : ℕ, (∑ i ∈ X, bit P a i) = m := by
  unfold bit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact ⟨_,rfl⟩

lemma vals_near (g : 3 ≤ x) : Nearby (val P a x) X := by
  refine ⟨fun i _ => by unfold val;linarith only [g,(bit_range P a i).1],?_⟩
  intro i _ j _
  unfold val
  linarith only [g,(bit_range P a i).2,(bit_range P a j).1]

lemma val_squared (P : CubeFamily α) (a : ℕ) (x : ℝ) (i : α) :
    (val P a x i)^2 = x^2+(2*x+1)*bit P a i := by
  unfold val bit
  split <;> ring

noncomputable def flat (r h : ℕ) (x : ℝ) := (r+1:ℝ)*r*x^2-h*(h+1:ℝ)
noncomputable def slope (r h : ℕ) (x : ℝ) := 2*r*x+2*h
noncomputable def bonus (r a h : ℕ) (x : ℝ) := den r + 2*((r:ℝ)-h)*(x-a)

lemma integer_gap (m h : ℕ) :
    0 ≤ ((m:ℝ)-h)*(m-h-1) := by
  rcases le_or_gt m h with p|p
  · have a : (m:ℝ) ≤ h := by exact_mod_cast p
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a) (by linarith)
  have a : (h:ℝ)+1 ≤ m := by exact_mod_cast (show h+1 ≤ m by omega)
  exact mul_nonneg (by linarith) (by linarith)

lemma edge_value (P : CubeFamily α) (a h : ℕ) (x : ℝ) (n : #X = r+1) :
    flat r h x + ∑ i ∈ X, slope r h x * bit P a i ≤ cross (val P a x) X := by
  obtain ⟨m,g⟩ := bit_count P a X
  have s : (∑ i ∈ X, val P a x i) = (#X:ℝ)*x+m := by
    simp only [val,sum_add_distrib,sum_const,nsmul_eq_mul,g]
  have t : squares (val P a x) X = (#X:ℝ)*x^2+(2*x+1)*m := by
    simp only [squares,val_squared,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,g]
  rw [cross,s,t,← mul_sum,g,n]
  unfold flat slope
  push_cast
  linarith only [integer_gap m h]



lemma den_formula (E : 2^r-1=r*a+h) : den r = (r:ℝ)*a+h := by
  have e := congrArg Nat.cast (α:=ℕ) (β:=ℝ) E
  rw [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_one,Nat.cast_add,Nat.cast_mul] at e
  exact e

noncomputable def debit (r a h : ℕ) (x : ℝ) := den r*x^2+a*bonus r a h x

lemma degree_value (P : CubeFamily α) (i : α) (E : 2^r-1=r*a+h)
    (w : h < r) (u : (a:ℝ) ≤ x) :
    den r * (val P a x i)^2 + bonus r a h x * #(P.filter (i ∈ ·)) ≤
      debit r a h x + #(P.filter (i ∈ ·))*(slope r h x * bit P a i) := by
  have z : 0 < den r := den_pos (show 0 < r by omega)
  have v : (h:ℝ) ≤ r := by exact_mod_cast w.le
  have b : 0 ≤ bonus r a h x :=
    add_nonneg z.le (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr v)) (sub_nonneg.mpr u))
  rw [val_squared,debit]
  unfold bit
  split
  next q =>
    have n : (a:ℝ)+1 ≤ #(P.filter (i ∈ ·)) := by exact_mod_cast q
    have g : slope r h x - bonus r a h x = den r + 2*h*(x-a) := by
      rw [slope,bonus,den_formula E]
      ring
    have t := mul_le_mul_of_nonneg_right n (show 0 ≤ slope r h x - bonus r a h x by
      rw [g];exact add_nonneg z.le (mul_nonneg (by positivity) (sub_nonneg.mpr u)))
    have m : den r*(2*x+1) + bonus r a h x = (a+1:ℝ)*slope r h x := by
      rw [slope,bonus,den_formula E]
      ring
    linarith only [t,m]
  next q =>
    have n : (#(P.filter (i ∈ ·)):ℝ) ≤ a := by exact_mod_cast le_of_not_gt q
    linarith only [mul_le_mul_of_nonneg_left n b]

lemma degree_total (p : P ⊆ V.powerset) (f : Uniform P r) :
    (∑ i ∈ V, (#(P.filter (i ∈ ·)):ℝ)) = #P*(r+1:ℝ) := by
  have e := incidence p (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  rw [e,sum_congr rfl (show ∀ X ∈ P, (#X:ℝ) = (r+1:ℝ) from
    fun X v => by rw [f X v];push_cast;rfl),sum_const,nsmul_eq_mul]

noncomputable def returnRate (r a h : ℕ) (x : ℝ) :=
  flat r h x + (r+1:ℝ)*bonus r a h x

lemma total_value (p : P ⊆ V.powerset) (f : Uniform P r)
    (E : 2^r-1=r*a+h) (w : h < r) (u : (a:ℝ) ≤ x) :
    den r * squares (val P a x) V + #P*returnRate r a h x ≤
      #V*debit r a h x + ∑ X ∈ P, cross (val P a x) X := by
  have q := sum_le_sum (s:=P) fun X hX => edge_value P a h x (f X hX)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← incidence p
    (fun _ i => slope r h x * bit P a i)] at q
  simp only [sum_const,nsmul_eq_mul] at q
  have d := sum_le_sum (s:=V) fun i _ => degree_value P i E w u
  rw [sum_add_distrib,← mul_sum,← mul_sum,degree_total p f,sum_add_distrib,
    sum_const,nsmul_eq_mul] at d
  unfold squares returnRate
  linarith only [q,d]



theorem average_degree (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P r) (z : 3 ≤ r) (E : 2^r-1=r*a+h) (w : h < r)
    (m : 3 ≤ x) (u : (a:ℝ) ≤ x) (g : #V*debit r a h x ≤ #P*returnRate r a h x) :
    FC V P := by
  obtain ⟨i,t⟩ := v
  have y : val P a x i ≠ 0 := by unfold val;linarith only [m,(bit_range P a i).1]
  refine rayleigh_uniform p l ⟨i,t,y⟩ (by omega) f (fun _ _ _ => vals_near m) ?_
  linarith only [g,total_value p f E w u]

theorem four_uniform (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P 3) (m : 17*#V ≤ 30*#P) : FC V P := by
  refine average_degree v p l f (by decide) (a:=2) (h:=1) (x:=3) (by decide)
    (by decide) (by norm_num) (by norm_num) ?_
  have g : 17*(#V:ℝ) ≤ 30*(#P:ℝ) := by exact_mod_cast m
  norm_num [debit,returnRate,flat,bonus,den]
  linarith only [g]

theorem five_uniform (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P 4) (m : 97*#V ≤ 131*#P) : FC V P := by
  refine average_degree v p l f (by decide) (a:=3) (h:=3) (x:=4) (by decide)
    (by decide) (by norm_num) (by norm_num) ?_
  have g : 97*(#V:ℝ) ≤ 131*(#P:ℝ) := by exact_mod_cast m
  norm_num [debit,returnRate,flat,bonus,den]
  linarith only [g]


end Frankl.DegreeBound
