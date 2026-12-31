module

public import Frankl.PairSharpRange

/-!
# The least nonzero edge boundary in a cube
-/

@[expose] public section
namespace Frankl.PairMorphology
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma one_point (n : ℕ) : phi n 1 = n := by
  induction n with
  | zero =>
    rw [← reflection (by decide : 1 ≤ 2^0),pow_zero,show (1:ℕ)-1=0 by decide]
    simp [phi]
  | succ n ih =>
    rw [climb,ih]
    norm_cast

lemma point_profile (n : ℕ) : Admissible (1/2^n) (n/2^n : ℝ) := by
  refine ⟨n,1,by have := Nat.lt_two_pow_self (n:=n); omega,?_,?_⟩
  · rw [div_mul_cancel₀ _ (by positivity),Nat.cast_one]
  rw [one_point,Int.cast_natCast,div_mul_cancel₀ _ (by positivity)]

lemma nonempty_boundary (a : 0 < k) (b : k < 2^n) : (n:ℤ) ≤ phi n k := by
  induction n generalizing k with
  | zero => rw [pow_zero] at b; omega
  | succ n ih =>
    have low (j : ℕ) (l : 0 < j) (u : j ≤ 2^n) : (↑(n+1:ℕ) : ℤ) ≤ phi (n+1) j := by
      rw [climb]
      rcases u.eq_or_lt with e|e
      · subst j
        have z : phi n (2^n) = 0 := by
          rw [← reflection (le_refl (2^n)),Nat.sub_self]
          simp [phi]
        have v := Nat.lt_two_pow_self (n:=n)
        omega
      have v := ih l e
      omega
    rw [pow_succ] at b
    by_cases t : k ≤ 2^n
    · exact low k a t
    rw [← reflection (by rw [pow_succ]; omega)]
    exact low _ (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)


end Frankl.PairMorphology
