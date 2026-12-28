module

public import Frankl.Slice
public import Frankl.Transfer
public import Frankl.RankBoundary

/-!
# Entering an increasing event of density at most two thirds

We derive the integer profile tests in the two ranges used at a stop.
All counts in the cube are unnormalised.
-/
@[expose] public section
noncomputable section
namespace Frankl.StopProfile
open Finset

theorem full_cube (d : ℕ) : 2*F (2^d) = d*2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', F_even, Nat.succ_mul d, Nat.mul_left_comm d 2]
    omega

theorem weak (d k : ℕ) (h : k ≤ 2^d) : 2*F k ≤ d*k := by
  induction d generalizing k with
  | zero =>
    rw [pow_zero] at h
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp
  | succ d ih =>
    rw [pow_succ'] at h
    by_cases s : k ≤ 2^d
    · rw [Nat.succ_mul d]
      exact (ih k s).trans (Nat.le_add_right ..)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge s)
    have rle : r ≤ 2^d := by omega
    rw [F_pow_add d r rle, Nat.succ_mul d, Nat.mul_add d]
    have := ih r rle
    have := full_cube d
    omega

theorem simultaneous (d k : ℕ) :
    (3*k ≤ 2^d → 2*k+2*F k ≤ d*k) ∧
    (3*k ≤ 2*2^d → k+2*F k ≤ d*k) := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero]
    constructor <;> intro h <;> rw [show k = 0 by omega] <;> simp
  | succ d ih =>
    rw [pow_succ']
    constructor
    · intro small
      rw [Nat.succ_mul d]
      have := (ih k).2 small
      omega
    intro small
    by_cases s : k ≤ 2^d
    · rw [Nat.succ_mul d]
      have := weak d k s
      omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge s)
    have rle : 3*r ≤ 2^d := by omega
    rw [F_pow_add d r (by omega), Nat.succ_mul d, Nat.mul_add d]
    have := (ih r).1 rle
    have := full_cube d
    omega

theorem test (d k : ℕ) (h : 3*k ≤ 2*2^d) :
    k + 2*F (2^d-k) ≤ d*(2^d-k) := by
  have a := (simultaneous d k).2 h
  have u := F_complement d k (by omega)
  have b := full_cube d
  have v : d*(2^d-k)+d*k = d*2^d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

variable {α : Type*} [DecidableEq α] {s : Finset α} {B : CubeFamily α}

theorem entry (hs : B ⊆ s.powerset) (hr : Rising s B) (small : 3*#B ≤ 2*2^#s)
    (w : Finset α → ℝ) (lo : ∀ y ∈ s.powerset, 0 ≤ w y)
    (dec : ∀ y ∈ s.powerset, ∀ i ∈ s, w (insert i y) ≤ w y) :
    (∑ y ∈ s.powerset, if y ∈ B then w y else 0) ≤
      ∑ y ∈ s.powerset, ∑ i ∈ s, (enter B y i:ℝ)*w (insert i y) := by
  rw [← incoming_weight w lo dec B]
  have t := weighted_cut (a:=1) (b:=1) hs hr
    (fun k hk => by simpa using test #s k (by omega))
    (fun y => if y ∈ B then w y else 0)
    (fun y hy => by split <;> [exact lo y hy; exact le_rfl])
    (fun y _ h => by by_contra u; simp [u] at h)
  simpa using t

end Frankl.StopProfile
