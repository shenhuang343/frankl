module

public import Frankl.PairSharpSmall

/-!
# Exact extremal counts for every number of marked coordinates
-/

@[expose] public section
namespace Frankl.PairSharp
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

theorem example_at (n : ℕ) : Pure n ⌊target * 2^n⌋₊ := by
  by_cases h : n ≤ 2
  · exact tiny_example h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  rw [Nat.add_comm]
  exact pure_iff.mpr (floor_bad (by omega : 2 ≤ k))

theorem maximum (n : ℕ) : peak n = ⌊target * 2^n⌋₊ :=
  le_antisymm (peak_le n) (example_at n).le_peak

theorem exact_count (n : ℕ) : Count (n+2) (⌊target * 2^n⌋₊ + 1) := by
  rw [← maximum]
  exact sharp n

theorem count_marks (h : 2 ≤ n) : Count n (⌊target * 2^(n-2)⌋₊ + 1) := by
  have a := exact_count (n-2)
  rwa [Nat.sub_add_cancel h] at a

theorem between (n : ℕ) : (peak n:ℝ) < target * 2^n ∧ target * 2^n < (peak n:ℝ)+1 := by
  refine ⟨(div_lt_iff₀ (by positivity)).mp (strict_max (extremal n)),?_⟩
  rw [maximum]
  exact Nat.lt_floor_add_one _

theorem not_dyadic (n k : ℕ) : target ≠ (k:ℝ)/2^n := by
  intro h
  obtain ⟨a,b⟩ := between n
  rw [(eq_div_iff (by positivity)).mp h] at a b
  have l : peak n < k := by exact_mod_cast a
  have u : k < peak n + 1 := by exact_mod_cast b
  omega

theorem recurrence (h : 2 ≤ n) : peak (n+1) = 7*2^(n-2)-first n := by
  rw [maximum]
  exact (Nat.floor_eq_iff (target_pos _)).mpr ⟨(PairLimits.round_down h).1.le,(PairLimits.round_down h).2⟩

theorem every_scale (n : ℕ) :
    0 < target-fraction n ∧ target-fraction n < 1/2^n := by
  refine ⟨sub_pos.mpr (below n),?_⟩
  rw [PairLimits.fraction,sub_lt_iff_lt_add,← add_div,lt_div_iff₀ (by positivity),add_comm]
  exact (between n).2


end Frankl.PairSharp
