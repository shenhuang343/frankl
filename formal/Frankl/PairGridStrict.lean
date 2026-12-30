module

public import Frankl.PairBinaryLimit

/-!
# Neither endpoint of a finite bracket can equal the limiting density
-/

@[expose] public section
namespace Frankl.PairLimits
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {n k b j r : ℕ} {s t u : ℝ}

lemma low_stays (e : lo n = lo (n+1)) :
    (bracket (n+1)).right = 2*(bracket n).right ∧
    (bracket (n+1)).left = middle (bracket n) := by
  have h : first (n+1) = 2*first n := by
    rw [lo,lo,sub_right_inj,pow_succ] at e
    field_simp at e
    exact_mod_cast (show (first (n+1):ℝ) = 2*first n by linarith only [e])
  by_cases m : 0 < middle (bracket n) <;> simp [first,bracket,step,m] at h ⊢
  omega

lemma high_stays (e : hi (n+1) = hi n) :
    (bracket (n+1)).right = middle (bracket n) := by
  have h : first (n+1)+1 = 2*first n := by
    rw [hi,hi,sub_right_inj,pow_succ] at e
    field_simp at e
    exact_mod_cast (show (first (n+1):ℝ)+1 = 2*first n by linarith only [e])
  by_cases m : 0 < middle (bracket n) <;> simp [first,bracket,step,m] at h ⊢
  omega

lemma left_nonpos (n : ℕ) : (bracket n).left ≤ 0 := by
  have h := bracket_valid n
  rw [← h.low]
  exact h.excludes _ le_rfl

lemma low_growth (e : ∀ j ≥ n, lo j = lo (j+1)) (k : ℕ) :
    (bracket (n+k)).right ≥ (k:ℤ)+1 := by
  induction k with
  | zero => simpa using (show 1 ≤ (bracket n).right by have := (bracket_valid n).pos;omega)
  | succ k ih =>
    rw [← Nat.add_assoc,(low_stays (e _ (Nat.le_add_right _ k))).1]
    omega

lemma left_growth (e : ∀ j ≥ n, lo j = lo (j+1)) (k : ℕ) :
    (bracket (n+6+k)).left ≥ (bracket (n+6)).left + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have b := low_growth e (6+k)
    rw [← Nat.add_assoc] at b
    rw [← Nat.add_assoc,(low_stays (e _ (by omega))).2,middle]
    omega

lemma right_decay (e : ∀ j ≥ n, hi (j+1) = hi j) (k : ℕ) :
    (bracket (n+k)).right ≤ (bracket n).right - 6*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,high_stays (e _ (by omega)),middle]
    have := left_nonpos (n+k)
    omega

theorem strictly_inside (n : ℕ) : lo n < target ∧ target < hi n := by
  constructor
  · by_contra! h
    have e (j) (b : n ≤ j) : lo j = lo (j+1) :=
      le_antisymm (lo_step j) (((approximates (j+1)).1.trans h).trans (lo_mono b))
    let r := (-(bracket (n+6)).left).toNat+1
    have a := left_growth e r
    have b := left_nonpos (n+6+r)
    unfold r at a b
    omega
  by_contra! h
  have e (j) (b : n ≤ j) : hi (j+1) = hi j :=
    le_antisymm (hi_step j) (((hi_anti b).trans h).trans (approximates (j+1)).2)
  have a := right_decay e (bracket n).right.toNat
  have b := (bracket_valid (n+(bracket n).right.toNat)).pos
  omega

end Frankl.PairLimits
