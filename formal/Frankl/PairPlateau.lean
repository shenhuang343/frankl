module

public import Frankl.PairFourTest

/-!
# The exact failure fraction from seven to eleven marks
-/

@[expose] public section
namespace Frankl.PairCounting
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

theorem equal_limit (a : 4 ≤ k) (b : k ≤ 8) :
    PairLimits.lo k = 27/32 := by
  have h : PairLimits.lo 4 = 27/32 := by
    rw [PairLimits.lo,show first 4 = 1 by decide +kernel]
    norm_num
  have u : PairLimits.lo 8 = 27/32 := by
    rw [PairLimits.lo,show first 8 = 16 by decide +kernel]
    norm_num
  exact le_antisymm ((lo_mono b).trans_eq u) (h.ge.trans (lo_mono a))

theorem fraction_eq (a : 5 ≤ n) (b : n ≤ 9) :
    PairLimits.fraction n = 27/32 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  rw [Nat.add_comm,PairLimits.fraction,PairSharp.recurrence (by omega : 2 ≤ k)]
  exact (PairLimits.ratio (n:=k) (by omega)).trans (equal_limit (by omega) (by omega))

omit [DecidableEq α] in
lemma lower_level (a : 5 ≤ #V) (b : #V ≤ 9) (fit : A ⊆ V.powerset) (h : peak #V ≤ #A) :
    Base V A := by
  have x : PairLimits.fraction #V ≤ QuarterFC.level V A :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  rw [fraction_eq a b] at x
  exact ⟨fit,by unfold lack;linarith only [x],b⟩

theorem size_eq (a : 5 ≤ #V) (b : #V ≤ 9) (m : Form V A) : #A = peak #V := by
  have x := m.level.trans (fraction_eq a b).symm
  rw [QuarterFC.level,PairLimits.fraction,div_left_inj₀ (by positivity)] at x
  exact_mod_cast x


end Frankl.PairCounting
