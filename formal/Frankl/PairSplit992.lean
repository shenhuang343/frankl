module

public import Frankl.PairSplitLoss

/-!
# Three possible directional imbalances for the next six dimensions
-/

@[expose] public section
namespace Frankl.PairSecond
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting PairAll

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

theorem cost992 : phi 14 992 = 4128 := by decide +kernel

lemma positions (h : 2*k ≤ 992)
    (b : (992-2*k)+edges 13 k+edges 13 (992-k) < 4134) :
    k = 0 ∨ k = 480 ∨ k = 496 := by
  have g := last_gaps k h
  have z := loss_price h
  rw [cost992] at z
  norm_num at g
  omega

lemma stable_grid (l : 9 ≤ n) (u : n ≤ 14) :
    (first n:ℝ) = (31/512)*2^n := by
  have y : PairLimits.lo n = 865/1024 := by
    have e : PairLimits.lo 14 = 865/1024 := by
      rw [PairLimits.lo,show first 14 = 992 by decide +kernel]
      norm_num
    exact le_antisymm ((lo_mono u).trans_eq e) (lo9.ge.trans (lo_mono l))
  rw [PairLimits.lo] at y
  have r : (first n:ℝ)/(2*2^n) = 31/1024 := by linarith only [y]
  rw [div_eq_iff (by positivity)] at r
  rw [r]
  ring


end Frankl.PairSecond
