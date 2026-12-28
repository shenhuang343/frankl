module

public import Frankl.RoundBounds
public import Frankl.RoundedEdges

/-!
# The correction plan at the positive root and its sufficient average
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ}

noncomputable def certPlan (r a h : ℕ) : DegreePlan :=
  ⟨r,a,h,den r,a+root r a h⟩

lemma plan_range (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r) :
    (certPlan r a h).Range := by
  obtain ⟨t,j,_⟩ := Critical.optimal_degree (by omega) e s
  have b : 3 ≤ a ∧ 18/5 ≤ (a:ℝ)+root r a h := by
    rcases z.eq_or_lt with rfl|v
    · norm_num at e
      obtain rfl : a = 3 := by omega
      have l := (cutoffs (a:=3) (by decide) s).1
      exact ⟨le_rfl,by push_cast at l ⊢;linarith only [l]⟩
    have g := larger v s e
    have y : (6:ℝ) ≤ a := by exact_mod_cast (show 6 ≤ a by omega)
    exact ⟨by omega,by linarith only [y,(root_spec r a h).1]⟩
  have m : 15 ≤ den r := by
    rw [den_formula e]
    have y : 15 ≤ r*a+h := by
      have l := Nat.pow_le_pow_right (by decide : 0 < 2) z
      omega
    exact_mod_cast y
  refine ⟨?_,?_,?_,?_,den_formula e,m,b.2,?_,?_⟩
  · dsimp only [certPlan];exact_mod_cast z
  · dsimp only [certPlan];exact_mod_cast b.1
  · dsimp only [certPlan];exact_mod_cast t
  · dsimp only [certPlan];exact_mod_cast s
  · exact le_add_of_nonneg_right (root_spec r a h).1
  dsimp only [certPlan]
  linarith only [(cutoffs (a:=a) (by omega) s).2,(root_spec r a h).1]

noncomputable def roundedBound (r a h : ℕ) :=
  (r+1:ℝ)*(certPlan r a h).bill / (certPlan r a h).profit

theorem integral_average (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P r) (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r)
    (m : #V*roundedBound r a h ≤ #P*(r+1:ℝ)) : FC V P := by
  have u := plan_range z e s
  refine rounded_complete v p l f (by omega) u.valid (a:=a) (h:=h) rfl rfl rfl rfl ?_
  rw [roundedBound,← mul_div_assoc,div_le_iff₀ u.profit_pos] at m
  apply le_of_mul_le_mul_left _ (show 0 < (r+1:ℝ) by positivity)
  linarith only [m]


end Frankl.DegreeBound
