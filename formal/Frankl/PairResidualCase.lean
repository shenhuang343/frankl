module

public import Frankl.PairSecondRecord

/-!
# The only residual case with at most two fixed directions
-/

@[expose] public section
namespace Frankl.PairEnumeration
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {k n c l j v q d r : ℕ}
variable {x y t s b h L T : ℝ} {D E : CubeFamily α} {f : α → ℝ}

lemma lower_pass (d : Cut V D) (m : Dominant V D i) (h : #V ≤ 9-c)
    (a : c ≤ 2) (b : 58 ≤ k) (u : k ≤ 80) (g : Record V D i (8-c) k l (budget c k)) :
    secondPass c k l = true := by
  by_cases e : c = 2
  · simp [secondPass,e]
  have r : 8-c = 7-c+1 := by omega
  have v : k < 2^(7-c+1) :=
    lt_of_lt_of_le (show k < 2^7 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [r] at g
  obtain ⟨j,p,t,x⟩ := lower_record d m (by omega) g (by omega) v
  rw [← r] at x
  exact more (by omega) t x

lemma final_pass (d : Cut V D) (m : Dominant V D i) (h : #V ≤ 9-c)
    (a : c ≤ 2) (b : 58 ≤ k) (u : k ≤ 80) (g : Record V D i (8-c) k l (budget c k))
    (s : sideSize k ≤ l) :
    c = 2 ∧ k = 80 ∧ l = 16 := by
  have r := lower_pass d m h a b u g
  apply remaining (l:=l) a b u (by have := g.half; omega)
  simp [admissible,s,g.passes,r]

theorem residual_case (d : Cut V D) (h : #V ≤ 9-c) (a : c ≤ 2) (b : 58 ≤ k)
    (u : k ≤ 80) (z : lack V D * 2^(9-c) = k)
    (x : rim V D * 2^(9-c) < budget c k)
    (y : ∀ i ∈ V, (sideSize k:ℝ) ≤ lack (V.erase i) (face₁ i (V.erase i) D)*2^(8-c)) :
    c = 2 ∧ k = 80 ∧ ∃ i ∈ V, lack (V.erase i) (face₁ i (V.erase i) D)*2^(8-c) = 16 := by
  have p : (0:ℝ) < 2^(9-c) := by positivity
  have v : k < 2^(9-c) :=
    lt_of_lt_of_le (show k < 2^7 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have l : 0 < lack V D := by
    apply pos_of_mul_pos_left _ p.le
    rw [z]
    exact_mod_cast (show 0 < k by omega)
  have t : lack V D < 1 := by
    apply lt_of_mul_lt_mul_right _ p.le
    rw [z,one_mul]
    exact_mod_cast v
  obtain ⟨i,m⟩ := dominant d l t
  rw [show 9-c = 8-c+1 by omega] at z x
  obtain ⟨j,g⟩ := record d m (by omega) z x
  have e := y i m.mem
  rw [g.upper] at e
  obtain ⟨s,w,r⟩ := final_pass d m h a b u g (Nat.cast_le.mp e)
  exact ⟨s,w,i,m.mem,by rw [g.upper,r];norm_num⟩


end Frankl.PairEnumeration
