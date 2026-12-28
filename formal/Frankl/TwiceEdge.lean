module

public import Frankl.TwicePoint

/-!
# The common fractional part of the sum around an edge
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ} {p : DegreePlan}

noncomputable def offset (p : DegreePlan) (u : ℝ) :=
  (1-u)*Int.fract (p.level 0)+u*Int.fract (p.level 1)
noncomputable def jump (p : DegreePlan) :=
  tilt (p.level 1)-tilt (p.level 0)
noncomputable def diff (p : DegreePlan) :=
  fracVar (p.level 1)-fracVar (p.level 0)

lemma gap_integer {z : ℝ} (i : ∃ m : ℤ, z = m) : 0 ≤ z*(z-1) := by
  obtain ⟨m,rfl⟩ := i
  rcases le_or_gt m 0 with h|h
  · have v : (m:ℝ) ≤ 0 := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos v (by linarith only [v])
  have v : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  exact mul_nonneg (by linarith only [v]) (sub_nonneg.mpr v)

lemma offset_ineq (p : DegreePlan) (u y : ℝ) (i : ∃ m : ℤ, y+offset p u = m) :
    fracVar (p.level 0) + u*diff p -
      (Int.fract (p.level 1)-Int.fract (p.level 0))^2*u*(u-1)+
      (tilt (p.level 0)+jump p*u)*y ≤ y^2 := by
  have b := gap_integer i
  unfold offset at b
  unfold diff fracVar jump tilt
  linarith only [b]

lemma integral_core (v : p.Range) (u : p.a = (a:ℝ)) (e : p.h = (h:ℝ)) :
    (p.r-p.h)*p.level 0+p.h*p.level 1 = ((h:ℤ)*(a+1):ℤ) := by
  rw [p.level_zero,p.level_one,v.formula,sub_self,zero_mul,zero_mul,e,u]
  push_cast
  ring

noncomputable def state (p : DegreePlan) (P : CubeFamily α) (a h : ℕ) (i : α) :=
  stepAt (p.level (bit P a i)) (star P a h i)

lemma level_sum (p : DegreePlan) (P : CubeFamily α) (a : ℕ) (X : Finset α) :
    ∑ i ∈ X, p.level (bit P a i) =
      #X*p.level 0 + (∑ i ∈ X, bit P a i)*(p.level 1-p.level 0) := by
  have u : ∀ i ∈ X, p.level (bit P a i) =
      p.level 0 + bit P a i*(p.level 1-p.level 0) := by
    intro i _
    rcases bit_cases P a i with t|t <;> rw [t] <;> ring
  rw [sum_congr rfl u,sum_add_distrib,sum_const,nsmul_eq_mul,sum_mul]

lemma edge_residue (v : p.Range) (g : p.r = (r:ℝ)) (u : p.a = (a:ℝ)) (e : p.h = (h:ℝ))
    (P : CubeFamily α) (hX : #X = r+1) :
    ∃ m : ℤ, (∑ i ∈ X, state p P a h i)+offset p (above P a h X) = m := by
  choose n c using fun i => step_residue (p.level (bit P a i)) (star P a h i)
  obtain ⟨z,y⟩ := bit_count P a X
  refine ⟨(∑ i ∈ X, n i)-h*(a+1)-
      (1-((z:ℤ)-h))*⌊p.level 0⌋-((z:ℤ)-h)*⌊p.level 1⌋,?_⟩
  have s := sum_congr (s₁:=X) rfl fun i _ => c i
  rw [sum_add_distrib,level_sum,hX,y] at s
  have l := integral_core v u e
  rw [g,e] at l
  unfold state offset above
  rw [y]
  push_cast at s l ⊢
  have q := Int.floor_add_fract (p.level 0)
  have t := Int.floor_add_fract (p.level 1)
  linarith only [s,l,congrArg (fun x => (1-((z:ℝ)-h))*x) q,
    congrArg (fun x => ((z:ℝ)-h)*x) t]


end Frankl.TwoRounds
