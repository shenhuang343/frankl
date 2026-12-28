module

public import Frankl.MassLines

/-!
# Binary edge counts in the upper half of a dyadic interval
-/

@[expose] public section
namespace Frankl.BinaryGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {b k : ℕ}

lemma middle (lo : 3*2^k ≤ 2*b) (hi : 4*b ≤ 7*2^k) :
    4*Frankl.F b + 5*2^k ≤ 2*(k*b) + 4*b := by
  cases k with
  | zero =>
    rw [pow_zero] at lo hi
    omega
  | succ k =>
    rw [pow_succ] at lo hi
    obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show 2^(k+1)+2^k ≤ b by
      rw [pow_succ]; omega)
    rw [add_assoc] at e
    have eq : b = 2^k*2+(2^k+t) := by rw [← pow_succ]; exact e
    have c := (simultaneous (k+1) t).1 (by rw [pow_succ];omega)
    have j := full_cube (k+1)
    have u := full_cube k
    have v : (k+1)*b=(k+1)*2^(k+1)+k*2^k+2^k+(k+1)*t := by
      rw [e,Nat.mul_add,Nat.mul_add, Nat.succ_mul k (2^k)]
      omega
    have f := F_pow_add (k+1) (2^k+t) (by rw [pow_succ]; omega)
    rw [← e,F_pow_add k t (by omega)] at f
    rw [pow_succ]
    omega

lemma last (lo : 7*2^k ≤ 4*b) (hi : b ≤ 2*2^k) :
    2*Frankl.F b + 6*2^k ≤ k*b + 4*b := by
  let u := 2^(k+1)-b
  have e : b+u = 2^(k+1) := by unfold u; rw [pow_succ]; omega
  have c := (simultaneous k u).1 (by rw [pow_succ] at e;omega)
  have j := full_cube (k+1)
  have v : (k+1)*2^(k+1)=k*b+b+(k+1)*u := by
    rw [← e,Nat.mul_add,Nat.succ_mul k b]
  have f := F_complement (k+1) u (by omega)
  rw [show 2^(k+1)-u=b by omega,Nat.succ_mul k u] at f
  rw [Nat.succ_mul k u] at v
  rw [pow_succ] at e
  omega



noncomputable def residue (k b : ℕ) := (Frankl.F b : ℝ) - k/2*(b:ℝ)

lemma two_bounds (lo : 2^k ≤ b) (hi : b ≤ 2*2^k) :
    (residue k b ≤ 0 ∨ residue k b ≤ 3*(b:ℝ)/2 - 2*2^k) ∧
    (residue k b ≤ 0 ∨ residue k b ≤ 4*(b:ℝ)/3 - 7*2^k/4 ∨
       residue k b ≤ 11*(b:ℝ)/6 - 8*2^k/3) := by
  have w : (b:ℝ) ≤ 2*2^k := by exact_mod_cast hi
  unfold residue
  by_cases s : 3*b ≤ 4*2^k
  · have p : 2*(Frankl.F b:ℝ) ≤ k*b := by exact_mod_cast low_profile lo s
    exact ⟨Or.inl (by linarith),Or.inl (by linarith)⟩
  have p : 2*(Frankl.F b:ℝ) + 4*2^k ≤ k*b + 3*b := by
    exact_mod_cast high_profile (le_of_not_ge s) hi
  refine ⟨Or.inr (by linarith),Or.inr ?_⟩
  rcases le_total (2*b) (3*2^k) with g|g
  · have t : 2*(b:ℝ) ≤ 3*2^k := by exact_mod_cast g
    exact Or.inl (by linarith)
  rcases le_total (4*b) (7*2^k) with a|a
  · have z : 4*(Frankl.F b:ℝ) + 5*2^k ≤ 2*(k*b)+4*b := by exact_mod_cast middle g a
    have t : 3*(2:ℝ)^k ≤ 2*b := by exact_mod_cast g
    exact Or.inl (by linarith)
  have z : 2*(Frankl.F b:ℝ) + 6*2^k ≤ k*b + 4*b := by exact_mod_cast last a hi
  exact Or.inr (by linarith)


end Frankl.BinaryGap
