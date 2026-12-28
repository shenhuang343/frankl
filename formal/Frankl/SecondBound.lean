module

public import Frankl.SecondMargins
public import Frankl.SecondSum

/-!
# A sufficient average at every uniformity from five onward
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ} {F : ℝ}

noncomputable def factor (r : ℕ) := den r+den r/(r+1:ℝ)
noncomputable def target (r a h : ℕ) (F : ℝ) :=
  (r+1:ℝ)*bill (certPlan r a h) F / profit (certPlan r a h) F

lemma quotient (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r) :
    h ≤ a ∧ 4*((a:ℝ)+1)+2 ≤ factor r := by
  rw [factor,den_formula e]
  rcases z.eq_or_lt with rfl|j
  · norm_num at e
    obtain rfl : a = 3 := by omega
    obtain rfl : h = 3 := by omega
    norm_num
  have u := larger j s e
  have l : 6 ≤ (a:ℝ) := by exact_mod_cast (show 6 ≤ a by omega)
  have g : 5 ≤ (r:ℝ) := by exact_mod_cast (show 5 ≤ r by omega)
  exact ⟨by omega,le_add_of_le_of_nonneg (by
    linarith only [l,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) a),
      Nat.cast_nonneg (α:=ℝ) h]) (by positivity)⟩

lemma top_level (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r) :
    ∀ i : ℝ, i = 0 ∨ i = 1 → |(certPlan r a h).level i| ≤ (a:ℝ)+i := by
  have u := (quotient z e s).1
  have m := plan_range z e s
  have t : 3 ≤ (a:ℝ) := m.degree
  have v := (root_spec r a h).1
  have l : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith only [t])
  intro i hi
  rcases hi with rfl|rfl
  · rw [(plan_match e s).1,abs_of_nonneg (by positivity : 0 ≤ (h:ℝ)*root r a h)]
    apply le_of_mul_le_mul_left _ (show 0 < (r+1:ℝ) by positivity)
    have x := mul_le_mul_of_nonneg_left (cutoffs l s).2.le (Nat.cast_nonneg (α:=ℝ) h)
    have q : (h:ℝ) ≤ a := by exact_mod_cast u
    have g : (h:ℝ) ≤ r := by exact_mod_cast s.le
    linarith only [x,q,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) a)]
  exact m.level_bound 1 (Or.inr rfl)

lemma full_scale (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r)
    (l : factor r ≤ F) (u : F ≤ den r+a) : Scale (certPlan r a h) F := by
  have m := plan_range z e s
  have b : 15 ≤ den r := m.large
  refine ⟨m,(quotient z e s).2.trans l,?_,u,top_level z e s⟩
  exact le_trans (le_add_of_nonneg_right (div_nonneg (by linarith only [b] : 0 ≤ den r)
    (by positivity : 0 ≤ (r+1:ℝ)))) l

lemma factor_le (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r) :
    factor r ≤ den r+a := by
  unfold factor
  gcongr
  rw [div_le_iff₀ (by positivity : 0 < (r+1:ℝ)),den_formula e]
  have q : (h:ℝ) ≤ a := by exact_mod_cast (quotient z e s).1
  linarith only [q]

theorem varying_average (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P r) (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r)
    (b : factor r ≤ F) (y : F ≤ den r+a)
    (m : #V*target r a h F ≤ #P*(r+1:ℝ)) : FC V P := by
  have u := full_scale z e s b y
  refine complete v p l f (by omega) u.possible (a:=a) (h:=h) rfl rfl rfl rfl ?_
  rw [target,← mul_div_assoc,div_le_iff₀ u.profit_pos] at m
  apply le_of_mul_le_mul_left _ (show 0 < (r+1:ℝ) by positivity)
  linarith only [m]

theorem twice_average (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P r) (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r)
    (m : #V*target r a h (factor r) ≤ #P*(r+1:ℝ)) : FC V P :=
  varying_average v p l f z e s le_rfl (factor_le z e s) m


end Frankl.TwoRounds
