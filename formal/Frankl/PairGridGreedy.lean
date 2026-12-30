module

public import Frankl.PairGridGap

/-!
# The leftmost dyadic point satisfying a strict edge condition
-/

@[expose] public section
namespace Frankl.PairLimits
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {n k b j r : ℕ} {s t u : ℝ}

lemma Valid.advance {c : Interval} (a : Valid n c) :
    Valid (n+1) (step c) := by
  have z : gap (n+1) (2*c.start+1) = middle c := by
    rw [odd_gap,a.low,a.high,middle]
  have h := a.lt
  unfold step
  split
  next g =>
    constructor
    · dsimp;rw [pow_succ];omega
    · exact (even_gap _ _).trans (congrArg (2*·) a.low)
    · exact z
    · exact g
    exact fun _ b => a.no_earlier b
  next g =>
    constructor
    · dsimp;rw [pow_succ];omega
    · exact z
    · dsimp
      rw [show 2*c.start+1+1 = 2*(c.start+1) by omega,even_gap,a.high]
    · exact mul_pos (by norm_num) a.pos
    intro k b
    dsimp at b
    rcases show k ≤ 2*c.start ∨ k = 2*c.start+1 by omega with m|m
    · exact a.no_earlier m
    rw [m,z]
    exact le_of_not_gt g

theorem bracket_valid (n : ℕ) : Valid n (bracket n) := by
  induction n with
  | zero => exact initial
  | succ n ih => exact ih.advance

def first (n : ℕ) := (bracket n).start+1

lemma first_size (n : ℕ) : first n ≤ 2^n := (bracket_valid n).lt

lemma first_pos (n : ℕ) : 0 < first n := Nat.succ_pos _

lemma first_works (n : ℕ) : 6*phi n (first n) < 25*(first n:ℤ) := by
  have a := bracket_valid n
  exact sub_pos.mp (show 0 < gap n (first n) by rw [first,a.high];exact a.pos)

lemma first_least (h : k < first n) : 25*(k:ℤ) ≤ 6*phi n k :=
  sub_nonpos.mp ((bracket_valid n).excludes k (Nat.le_of_lt_succ h))

def rows (n : ℕ) := 7*2^(n-2)-first n

theorem failures (h : 2 ≤ n) : Bad (n+3) (rows n) :=
  segment_obstruction h (first_size n) (first_works n)

lemma progression (n : ℕ) :
    first (n+1) = 2*first n ∨ first (n+1)+1 = 2*first n := by
  simp only [first,bracket,step]
  split <;> dsimp <;> omega

end Frankl.PairLimits
