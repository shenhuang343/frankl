module

public import Frankl.PairGridMoment
public import Frankl.PairProfileSum

/-!
# Working on a fixed dyadic denominator even for smaller cubes
-/

@[expose] public section
namespace Frankl.PairEnumeration
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {k n c l j v q d r : ℕ}
variable {x y t s b h L T : ℝ} {D E : CubeFamily α} {f : α → ℝ}

lemma cut_scaled (e : Cut V D) (h : #V ≤ n) :
    AtScale (lack V D) (rim V D) n := by
  have z : AtScale (lack V D) (rim V D) #V := by
    have a := card_le_card (sdiff_subset (s:=V.powerset) (t:=D))
    rw [card_powerset] at a
    exact ⟨_,a,(missing_count e.fit).symm,(profile_mark e.fit e.rises).trans_eq
      (div_mul_cancel₀ _ (by positivity)).symm⟩
  exact z.higher h

lemma cut_profile (e : Cut V D) (h : #V ≤ n) (u : lack V D*2^n = k) :
    k ≤ 2^n ∧ (edges n k:ℝ) ≤ rim V D*2^n := by
  obtain ⟨j,a,b,w⟩ := cut_scaled e h
  have eq : k = j := Nat.cast_injective (u.symm.trans b)
  subst j
  refine ⟨a,?_⟩
  unfold edges
  rcases le_total (phi n k) 0 with p|p
  · rw [Int.toNat_of_nonpos p,Nat.cast_zero]
    exact mul_nonneg (total_pos e) (by positivity)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg p]
  exact w

lemma twice (h : x*2^(n+1) = k) (a : (x-y)*2^n = l) (p : 0 ≤ y) :
    2*l ≤ k ∧ (x+y)*2^n = (↑(k-l:ℕ):ℝ) ∧ y*2^(n+1) = (↑(k-2*l:ℕ):ℝ) := by
  rw [pow_succ] at h
  have z : 2*(l:ℝ) ≤ k := by linarith only [a,h,mul_nonneg p (show (0:ℝ) ≤ 2^n by positivity)]
  have r : 2*l ≤ k := by exact_mod_cast z
  rw [Nat.cast_sub r,Nat.cast_sub (by omega : l ≤ k),pow_succ]
  push_cast
  exact ⟨r,by linarith only [h,a],by linarith only [h,a]⟩


end Frankl.PairEnumeration
