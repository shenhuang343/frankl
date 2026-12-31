module

public import Frankl.ThirtyOneHarris
public import Frankl.PairDoubleMoment

/-!
# Normalizing the two-coordinate inequality and the two section moments
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC PairFC PairGrid PairLimit PairClosure

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}

lemma div_maximum (z : 0 < m) (x : ℝ) :
    max (x/m) (1-x/m) = max x (m-x) / m := by
  rw [show 1-x/m=(m-x)/m by rw [sub_div,div_self z.ne']]
  rcases le_total x (m-x) with a|a
  · rw [max_eq_right a,max_eq_right (div_le_div_of_nonneg_right a z.le)]
  rw [max_eq_left a,max_eq_left (div_le_div_of_nonneg_right a z.le)]

theorem two_energy (p : Cut V D) (hi : i ∈ V) (hj : j ∈ V.erase i) :
    let h := QuarterFC.level V D
    let d := QuarterFC.direction V D i
    let e := QuarterFC.direction V D j
    let x := max h (1-h)-d
    5*h*(1-h)+d*d+x*(2*e-x) ≤ rim V D + 4*square V D := by
  dsimp only
  unfold QuarterFC.level QuarterFC.direction rim square
  rw [div_maximum (by positivity)]
  field_simp
  linarith only [two_reflected p.fit p.rises hi hj]

lemma elementary (p : Cut V D) :
    let h := QuarterFC.level V D
    4*h*(1-h) ≤ rim V D + 2*square V D := by
  dsimp only
  unfold QuarterFC.level rim square second FinerFC.total
  field_simp
  linarith only [second_moment p.fit p.rises]

lemma square_budget (o : i ∉ V) (a : Cut V A) (b : Cut V B) :
    (QuarterFC.direction (insert i V) (stack i A B) i)^2 +
    (square V A + square V B)/4 ≤ square (insert i V) (stack i A B) := by
  have z := stack_second o a.fit b.fit a.rises b.rises
  unfold square QuarterFC.direction
  rw [card_insert_of_notMem o,pow_succ (2:ℝ) #V]
  field_simp
  linarith only [z]

lemma side_energies (p : Cut V D) (hi : i ∈ V) :
    let h := QuarterFC.level V D
    let d := QuarterFC.direction V D i
    let s := rim V D
    let W := s/2 + square V D - 2*h*(1-h)
    (s+d)/4-h*(1-h) ≤ W ∧
      s/2-5*h*(1-h)/4+d*d/4-3*(s-d)/20-(s-d)*(s-d)/30 ≤ W := by
  have o := notMem_erase i V
  have g : Cut (insert i (V.erase i)) D := by rwa [insert_erase hi]
  have a := g.low
  have b := g.high
  have l := stack_rim o a b
  have h := square_budget o a b
  rw [← EdgeStability.split o g.fit,insert_erase hi] at l h
  obtain ⟨u,v⟩ := own_level p.fit hi
  dsimp only
  constructor
  · have y := (FinerFC.sections p.fit p.rises hi).gain
    unfold QuarterFC.level QuarterFC.direction rim square
    field_simp
    linarith only [y]
  have m := moment_bound a
  have n := moment_bound b
  rw [u] at m
  rw [v] at n
  unfold moment at m n
  rw [l]
  linarith only [m,n,h,mul_nonneg (total_pos a) (total_pos b)]


end Frankl.NearQuarter
