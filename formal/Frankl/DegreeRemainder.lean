module

public import Frankl.TightCriterion
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Arithmetic of the optimal degree bound
-/

@[expose] public section
namespace Frankl.Critical
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ}

lemma nonzero_residue (z : 2 ≤ r) : ¬ r ∣ 2^r - 1 := by
  intro h
  let p := r.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have y : p ∣ 2^r - 1 := dvd_trans (Nat.minFac_dvd _) h
  have c : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    intro k
    have x : p ∣ 2^r := k.trans (dvd_pow_self 2 (by omega))
    have a := Nat.dvd_sub x y
    rw [Nat.sub_sub_self Nat.one_le_two_pow] at a
    exact hp.not_dvd_one a
  have dvd : p ∣ 2^(p-1)-1 := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp c)
  have g := Nat.dvd_gcd y dvd
  have u : 2 ≤ p := hp.two_le
  have e : r.Coprime (p-1) := Nat.coprime_of_lt_minFac (by omega) (show p-1 < p by omega)
  rw [Nat.pow_sub_one_gcd_pow_sub_one,e.gcd_eq_one,pow_one] at g
  exact hp.not_dvd_one g

lemma optimal_degree (z : 3 ≤ r) (e : 2^r-1 = r*a+h) (s : h < r) :
    0 < h ∧ 2 ≤ a ∧ 2^r ≤ r*(a+1)+1 ∧ r*(a+1) ≤ 2^r+r-2 := by
  have b : 0 < h := by
    by_contra! i
    exact nonzero_residue (by omega : 2 ≤ r) ⟨a,by omega⟩
  have g : 2 ≤ a := by
    by_contra! u
    have y := Nat.mul_le_mul_left r (show a ≤ 1 by omega)
    rcases z.eq_or_lt with rfl|k
    · norm_num at e
      omega
    have x := growth k
    omega
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem parameters (z : 3 ≤ r) :
    ∃ a h : ℕ, 2 ≤ a ∧ 0 < h ∧ h < r ∧ 2^r-1 = r*a+h ∧
      2^r ≤ r*(a+1)+1 ∧ r*(a+1) ≤ 2^r+r-2 := by
  let a := (2^r-1)/r
  let h := (2^r-1)%r
  have m : h < r := Nat.mod_lt _ (by omega)
  have e : 2^r-1 = r*a+h := (Nat.div_add_mod (2^r-1) r).symm
  obtain ⟨x,y,g⟩ := optimal_degree z e m
  exact ⟨a,h,y,x,m,e,g⟩

end Frankl.Critical
