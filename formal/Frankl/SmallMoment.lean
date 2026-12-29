module

public import Frankl.SmallProfile

/-!
# Moment lower bounds with parity and one specified direction
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {a b : ℝ}

lemma Four.momentSum (v : Four V D) (a b : ℝ) :
    (∑ i ∈ V, (mark i D-a)*(mark i D-b)) =
      second V D - (a+b)*total V D + 4*a*b := by
  have u (x : ℝ) : (x-a)*(x-b) = x^2-(a+b)*x+a*b := by ring
  simp only [u,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,v.size,
    FinerFC.total,second]
  push_cast
  ring

lemma Four.moment (v : Four V D) (n : ∀ i ∈ V, 0 ≤ (mark i D-a)*(mark i D-b)) :
    (a+b)*total V D - 4*a*b ≤ second V D := by
  have t := sum_nonneg n
  rw [v.momentSum] at t
  linarith only [t]

lemma Four.focus (v : Four V D) (n : ∀ k ∈ V, 0 ≤ (mark k D-a)*(mark k D-b)) (hi : i ∈ V) :
    (a+b)*total V D - 4*a*b + (mark i D-a)*(mark i D-b) ≤ second V D := by
  have t := single_le_sum n hi
  rw [v.momentSum] at t
  linarith only [t]

theorem Four.squares (v : Four V D) :
    4*total V D - 16 ≤ second V D ∧ 6*total V D - 36 ≤ second V D := by
  have g (a : ℝ) := v.moment (a:=a) (b:=a) fun k _ => mul_self_nonneg (mark k D-a)
  constructor
  · linarith only [g 2]
  linarith only [g 3]

lemma gap (D : CubeFamily α) (i : α) (k : ℕ) (e : #D % 2 = k % 2) :
    mark i D ≤ k ∨ (k:ℝ)+2 ≤ mark i D := by
  have t := mark_without D i
  rcases (show #D ≤ k + 2*#(withoutCol D i) ∨ k + 2*#(withoutCol D i) + 2 ≤ #D by omega)
      with u|u
  · left
    have w : (#D:ℝ) ≤ k + 2*#(withoutCol D i) := by exact_mod_cast u
    linarith only [w,t]
  right
  have w : (k:ℝ) + 2*#(withoutCol D i) + 2 ≤ #D := by exact_mod_cast u
  linarith only [w,t]

lemma gap_prod (D : CubeFamily α) (i : α) (k : ℕ) (e : #D % 2 = k % 2) :
    0 ≤ (mark i D-k)*(mark i D-((k:ℝ)+2)) := by
  rcases gap D i k e with u|u
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [u]) (by linarith only [u])
  exact mul_nonneg (by linarith only [u]) (by linarith only [u])

theorem Four.even (v : Four V D) (e : #D % 2 = 0) :
    6*total V D - 32 ≤ second V D := by
  have t := v.moment fun k _ => gap_prod D k 2 e
  norm_num at t
  linarith only [t]

theorem Four.fifth (v : Four V D) (e : #D = 5) (hi : i ∈ V) (u : mark i D = #D) :
    4*total V D - 4 ≤ second V D := by
  have t := v.focus (fun k _ => gap_prod D k 1 (by omega)) hi
  rw [u,e] at t
  norm_num at t
  linarith only [t]

theorem Four.seventh (v : Four V D) (e : #D = 7) (hi : i ∈ V) :
    6*total V D - 36 + 2*(mark i D-3) ≤ second V D := by
  have t := v.focus (a:=3) (b:=3) (fun k _ => mul_self_nonneg _) hi
  have a := gap_prod D i 3 (by omega)
  norm_num at a
  linarith only [t,a]

end Frankl.EndpointFC
