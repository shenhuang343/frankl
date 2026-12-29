module

public import Frankl.SlopeTargets

/-!
# Closed intervals for rescaling the binary edge profile
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s : ℝ}

lemma between (p : Admissible h s) : 0 ≤ h ∧ h ≤ 1 := by
  obtain ⟨m,k,w,x,_⟩ := p
  have a : (0:ℝ) < 2^m := by positivity
  have b : (k:ℝ) ≤ 2^m := by exact_mod_cast w
  constructor
  · apply le_of_mul_le_mul_right _ a
    rw [x,zero_mul]
    exact Nat.cast_nonneg _
  apply le_of_mul_le_mul_right _ a
  rwa [x,one_mul]

lemma twice (p : Admissible h s) (u : h ≤ 1/2) :
    Admissible (2*h) (2*(s-h)) := by
  rcases (between p).1.eq_or_lt with a|a
  · subst h
    have z := p.unit (by norm_num)
    refine ⟨0,0,by norm_num,by simp,?_⟩
    simp only [phi,Nat.cast_zero,F_zero,mul_zero,sub_zero,pow_zero,mul_one,Int.cast_zero]
    linarith only [z]
  exact p.double a u

lemma middle_scale (p : Admissible h s) (l : 1/4 ≤ h) (u : h ≤ 1/2) :
    Admissible (4*h-1) (4*s-2) := by
  have a := twice (twice p u).reflect (by linarith only [l])
  convert a.reflect using 1 <;> ring

end Frankl.SharpFC
