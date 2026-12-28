module

public import Frankl.StoppedFibre
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Rank tails of a stable family at a stop

The input is one lower bound per rank. For the rows of size at least j,
the sum of the charges 2k-s is at least j times the number of rows at
rank j. The proof deriving these bounds from the geometry is external.
The result compares the entire tail to the corresponding Boolean tail.
-/
@[expose] public section
namespace Frankl.UpperRanks
open Finset

def coeff (s k : ℕ) : ℤ := 2*(k : ℤ) - s
def mass (f : ℕ → ℤ) (s j : ℕ) : ℤ := ∑ k ∈ Icc j s, f k
def cost (f : ℕ → ℤ) (s j : ℕ) : ℤ := mass (fun k => coeff s k * f k) s j
def cube (s k : ℕ) : ℤ := s.choose k

variable {s j : ℕ}

theorem peel (f : ℕ → ℤ) (h : j ≤ s) :
    mass f s j = f j + mass f s (j+1) := by
  have e : Icc j s = insert j (Icc (j+1) s) := by
    ext x
    simp only [mem_insert,mem_Icc]
    omega
  unfold mass
  rw [e,sum_insert (by simp)]

lemma peel_cost (f : ℕ → ℤ) (h : j ≤ s) :
    cost f s j = coeff s j * f j + cost f s (j+1) :=
  peel _ h

theorem next_coeff (h : j ≤ s) :
    ((j : ℤ) + 1) * cube s (j+1) = ((s : ℤ) - j) * cube s j := by
  unfold cube
  have a := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq s j)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at a
  linarith

theorem cube_cost {s j : ℕ} (h : j ≤ s) :
    cost (cube s) s j = j * cube s j := by
  by_cases last : j = s
  · subst j
    simp [cost,mass,coeff,cube]
    ring
  rw [peel_cost _ h,cube_cost (by omega : j+1 ≤ s),Nat.cast_add,Nat.cast_one,next_coeff h]
  unfold coeff
  ring
termination_by s-j

theorem cube_gap (h : j < s) :
    0 ≤ ((s : ℤ) - j) * cube s j - coeff s j * mass (cube s) s (j+1) := by
  rw [← next_coeff h.le,← Nat.cast_one (R := ℤ),← Nat.cast_add,
    ← cube_cost h]
  unfold cost mass
  rw [mul_sum,← sum_sub_distrib]
  apply sum_nonneg
  intro k hk
  rw [← sub_mul]
  have t := (mem_Icc.mp hk).1
  have u : 0 ≤ coeff s k - coeff s j := by unfold coeff; omega
  exact mul_nonneg u (Int.natCast_nonneg _)

theorem step {r n a b x y u v : ℤ} (pos : 0 < n-r) (nat : 0 ≤ r)
    (left : r*x ≤ u) (right : (n-r)*a*y ≤ b*v)
    (gap : 0 ≤ (n-r)*a-(2*r-n)*b) (rec : u = (2*r-n)*x+v) :
    (r*a)*(x+y) ≤ (a+b)*u := by
  have key :
      (n-r)*((a+b)*u-(r*a)*(x+y)) =
        ((n-r)*a-(2*r-n)*b)*(u-r*x) + r*(b*v-(n-r)*a*y) := by rw [rec]; ring
  have t : 0 ≤ (n-r)*((a+b)*u-(r*a)*(x+y)) := by
    rw [key]
    exact add_nonneg (mul_nonneg gap (sub_nonneg.mpr left))
      (mul_nonneg nat (sub_nonneg.mpr right))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right t pos)

theorem compare_tail {s j : ℕ} {f : ℕ → ℤ} (h : j ≤ s)
    (ranks : ∀ k, j ≤ k → k ≤ s → (k : ℤ)*f k ≤ cost f s k) :
    (j * cube s j)*mass f s j ≤ mass (cube s) s j * cost f s j := by
  by_cases last : j = s
  · subst j
    simp [mass,cost,coeff]
    apply le_of_eq
    ring
  have hx : j < s := by omega
  have next := compare_tail (j := j+1) (f := f) (by omega : j+1 ≤ s)
    (fun k a b => ranks k (by omega) b)
  rw [Nat.cast_add,Nat.cast_one,next_coeff h] at next
  rw [peel f h,peel (cube s) h]
  exact step (by omega : 0 < (s : ℤ)-j) (Int.natCast_nonneg _)
    (ranks _ le_rfl h) next (cube_gap hx) (peel_cost f h)
termination_by s-j

lemma cube_mass (s : ℕ) : mass (cube s) s 0 = (2 : ℤ)^s := by
  unfold mass cube
  rw [← Nat.range_succ_eq_Icc_zero]
  exact_mod_cast Nat.sum_range_choose s

theorem rank_three {f : ℕ → ℤ} (n : 3 ≤ s)
    (empty : f 0 = 1) (singleton : f 1 = 0) (pairs : f 2 ≤ 2)
    (ranks : ∀ k, 3 ≤ k → k ≤ s → (k : ℤ)*f k ≤ cost f s k) :
    (3 * cube s 3)*(mass f s 0-3) ≤
      mass (cube s) s 3 * (cost f s 0 + (s : ℤ) + 2*((s : ℤ)-4)) := by
  by_cases small : s = 3
  · subst s
    rw [peel_cost f (by decide : 0 ≤ 3),peel_cost f (by decide : 1 ≤ 3),
      peel_cost f (by decide : 2 ≤ 3),peel f (by decide : 0 ≤ 3),
      peel f (by decide : 1 ≤ 3),peel f (by decide : 2 ≤ 3)]
    simp [mass,cost,cube,coeff,empty,singleton]
    linarith
  have a := compare_tail n ranks
  norm_num at a
  have p : mass f s 0 - 3 ≤ mass f s 3 := by
    rw [peel f (by omega : 0 ≤ s),peel f (by omega : 1 ≤ s),peel f (by omega : 2 ≤ s)]
    norm_num [empty,singleton]
    omega
  have q : cost f s 3 ≤ cost f s 0 + (s : ℤ) + 2*((s : ℤ)-4) := by
    rw [peel_cost f (by omega : 0 ≤ s),peel_cost f (by omega : 1 ≤ s),
      peel_cost f (by omega : 2 ≤ s),empty,singleton]
    unfold coeff
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (s : ℤ)-4 by omega) (sub_nonneg.mpr pairs)]
  exact (mul_le_mul_of_nonneg_left p (by unfold cube; positivity : 0 ≤ 3*cube s 3)).trans
    (a.trans (mul_le_mul_of_nonneg_left q (sum_nonneg fun _ _ => Int.natCast_nonneg _)))

theorem cube_three (n : 3 ≤ s) :
    mass (cube s) s 3 = 2^s - 1 - s - cube s 2 := by
  have h := cube_mass s
  rw [peel _ (by omega : 0 ≤ s),peel _ (by omega : 1 ≤ s),peel _ (by omega : 2 ≤ s)] at h
  simp only [cube,Nat.choose_zero_right,Nat.choose_one_right,Nat.cast_one] at h ⊢
  linarith

end Frankl.UpperRanks
