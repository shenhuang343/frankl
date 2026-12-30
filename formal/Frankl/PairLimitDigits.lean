module

public import Frankl.PairGridStrict

/-!
# Exact rounded counts and a certified interval for the construction limit
-/

@[expose] public section
namespace Frankl.PairLimits
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {n k b j r : ℕ} {s t u : ℝ}

lemma bracket_rows (h : 2 ≤ n) :
    (rows n:ℝ)/2^(n+1) < target ∧ target < (rows n+1:ℝ)/2^(n+1) := by
  have e := width n
  rw [← ratio h] at e
  refine ⟨by rw [ratio h];exact (strictly_inside n).1,?_⟩
  rw [add_div]
  linarith only [e,(strictly_inside n).2]

theorem round_down (h : 2 ≤ n) :
    (rows n:ℝ) < target*2^(n+1) ∧ target*2^(n+1) < (rows n:ℝ)+1 :=
  ⟨(div_lt_iff₀ (by positivity)).mp (bracket_rows h).1,
    (lt_div_iff₀ (by positivity)).mp (bracket_rows h).2⟩

theorem floor_bad (h : 2 ≤ n) :
    Bad (n+3) ⌊target*2^(n+1)⌋₊ := by
  have a := (Nat.cast_nonneg (α:=ℝ) (rows n)).trans (round_down h).1.le
  rw [(Nat.floor_eq_iff a).mpr ⟨(round_down h).1.le,(round_down h).2⟩]
  exact failures h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem digits : rows 128 = 574903003914706116764186660732578768276 := by
  decide +kernel

theorem decimal :
    844744041715625600724382725848/10^30 < target ∧
    target < 844744041715625600724382725849/10^30 := by
  have e := bracket_rows (n:=128) (by decide)
  rw [digits] at e
  norm_num at e
  constructor <;> linarith only [e.1,e.2]

end Frankl.PairLimits
