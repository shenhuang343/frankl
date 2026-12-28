module

public import Frankl.LinearMorris

/-!
# Counting high points, low points and leaves
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


inductive Role
| high
| low
| leaf
deriving DecidableEq

open Role

variable {r a h : ℕ} {g : α → Role}

def assign {β : Type*} (g : α → Role) (U L F : β) (i : α) : β :=
  match g i with
  | high => U
  | low => L
  | leaf => F

def countRole (P : CubeFamily α) (g : α → Role) (v : Role) (i : α) :=
  ∑ X ∈ P with i ∈ X, #((X.erase i).filter (g · = v))

structure Pattern (V : Finset α) (P : CubeFamily α) (r a h : ℕ) (g : α → Role) : Prop where
  degree : ∀ i ∈ V, deg P i = assign g (a+1) (a+1) 1 i
  highs : ∀ i ∈ V, countRole P g high i = assign g ((a+1)*h) (a*h-1) 0 i
  leaves : ∀ i ∈ V, countRole P g leaf i = assign g 0 r (r-1) i

omit [DecidableEq α] in
lemma value_pos {U L F : ℝ} (g : α → Role) (p : 0 < U) (y : 0 < L) (x : 0 < F)
    (i : α) : 0 < assign g U L F i := by
  cases h : g i <;> simp [assign,h,p,y,x]

lemma neighbours_eq (u : Uniform P r) (g : α → Role) (U L F : ℝ) (i : α) :
    neighbours P (assign g U L F) i = (deg P i:ℝ)*(r:ℝ)*L +
    (countRole P g high i:ℝ)*(U-L) + (countRole P g leaf i:ℝ)*(F-L) := by
  have val (j : α) : assign g U L F j = L +
      (if g j = high then U-L else 0) + (if g j = leaf then F-L else 0) := by
    cases h : g j <;> simp [assign,h]
  unfold neighbours countRole
  rw [deg,← nsmul_eq_mul,smul_mul_assoc,← sum_const]
  push_cast
  simp only [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun X x => ?_
  obtain ⟨w,s⟩ := mem_filter.mp x
  have m : #(X.erase i) = r := by rw [card_erase_of_mem s,u _ w,Nat.add_sub_cancel]
  simp only [val,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,m]


structure Params (r a h : ℕ) : Prop where
  big : 3 ≤ r
  pos : 0 < h
  upper : h < r
  eqn : 2^r-1 = r*a+h

lemma Params.den_eq (p : Params r a h) : den r = (r:ℝ)*a + h := by
  have y := congrArg Nat.cast (α:=ℕ) (β:=ℝ) p.eqn
  push_cast [Nat.one_le_two_pow] at y
  exact y

lemma Params.amin (p : Params r a h) : 2 ≤ a :=
  (optimal_degree p.big p.eqn p.upper).2.1

lemma Params.xpos (p : Params r a h) : 1 ≤ a*h :=
  Nat.mul_pos (show 0 < a from lt_of_lt_of_le (by decide) p.amin) p.pos

lemma margins (p : Params r a h) (u : Uniform P r) (b : Pattern V P r a h g)
    (hi : i ∈ V) (U L F : ℝ) :
    neighbours P (assign g U L F) i - den r*assign g U L F i =
    assign g (((r:ℝ)-h)*(((a:ℝ)+1)*L-a*U))
      (((a:ℝ)*h-1)*(U-L)-h*L+r*F)
      (L-(r*(a:ℝ)-((r:ℝ)-h-1))*F) i := by
  rw [neighbours_eq u,b.degree i hi,b.highs i hi,b.leaves i hi,p.den_eq]
  cases q : g i <;>
    simp [assign,q,Nat.cast_sub p.xpos,Nat.cast_sub
      (show 1 ≤ r by have := p.big;omega)] <;> ring

end Frankl.SparseFailure
