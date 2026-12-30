module

public import Frankl.PairExactTwelve

/-!
# A midpoint recursion for the strict obstruction inequality
-/

@[expose] public section
namespace Frankl.PairLimits
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {n k b j r : ℕ} {s t u : ℝ}

def gap (n k : ℕ) : ℤ := 25*k-6*phi n k

lemma even_gap (n k : ℕ) : gap (n+1) (2*k) = 2*gap n k := by
  rw [gap,gap,even_profile]
  push_cast
  ring

lemma odd_profile (n k : ℕ) :
    phi (n+1) (2*k+1) = phi n k + phi n (k+1) + 1 := by
  rw [phi,phi,phi,Frankl.F_odd]
  push_cast
  ring

lemma odd_gap (n k : ℕ) :
    gap (n+1) (2*k+1) = gap n k + gap n (k+1) - 6 := by
  rw [gap,gap,gap,odd_profile]
  push_cast
  ring

structure Interval where
  start : ℕ
  left : ℤ
  right : ℤ

def middle (c : Interval) := c.left + c.right - 6
def step (c : Interval) : Interval :=
  if 0 < middle c then ⟨2*c.start,2*c.left,middle c⟩
  else ⟨2*c.start+1,middle c,2*c.right⟩

def bracket : ℕ → Interval
  | 0 => ⟨0,0,25⟩
  | n+1 => step (bracket n)

structure Valid (n : ℕ) (c : Interval) : Prop where
  lt : c.start < 2^n
  low : gap n c.start = c.left
  high : gap n (c.start+1) = c.right
  pos : 0 < c.right
  excludes : ∀ k ≤ c.start, gap n k ≤ 0

lemma initial : Valid 0 (bracket 0) := by
  constructor
  · decide
  · simp [gap,phi,bracket]
  · simp [gap,phi,bracket]
  · decide
  intro k h
  simp [bracket] at h
  simp [h,gap,phi]

lemma Valid.no_earlier {c : Interval} (a : Valid n c) (h : k ≤ 2*c.start) :
    gap (n+1) k ≤ 0 := by
  rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with m|m
  · conv_lhs => rw [m,even_gap]
    linarith only [a.excludes (k/2) (by omega)]
  conv_lhs => rw [m,odd_gap]
  linarith only [a.excludes (k/2) (by omega),a.excludes (k/2+1) (by omega)]

end Frankl.PairLimits
