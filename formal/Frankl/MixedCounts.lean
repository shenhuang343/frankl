module

public import Frankl.StrictBudget

/-!
# Arithmetic for the extra class at power-of-two petal sizes
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ}

lemma doubling (n : ℕ) : n+n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases n.eq_zero_or_pos with e|p
    · rw [e]
      decide
    rw [pow_succ]
    omega

lemma Params.at_boundary (p : Params r a h) (j : r = h+1) :
    3 ≤ a ∧ (∃ n : ℕ, r = 2^n) ∧ r ∣ a+1 := by
  have z := p.pos
  have w := p.big
  have e := p.eqn
  have s : r*(a+1) = 2^r := by
    have l : 1 ≤ 2^r := Nat.one_le_two_pow
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have t : 4 ≤ r := by
    by_contra! u
    obtain rfl : r = 3 := by omega
    norm_num at s
    omega
  have y : 3 ≤ a := by
    by_contra! u
    have x := Nat.mul_le_mul_left r (show a+1 ≤ 3 by omega)
    have k := growth t
    omega
  obtain ⟨n,_,b⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show r ∣ 2^r from ⟨a+1,s.symm⟩)
  refine ⟨y,⟨n,b⟩,Nat.dvd_of_mul_dvd_mul_left (k:=r) (by omega) ?_⟩
  rw [s,b,← pow_add]
  exact Nat.pow_dvd_pow _ (doubling n)

lemma Params.low_count (p : Params r a h) (j : r = h+1) :
    ∃ c u : ℕ, c+u = a ∧ r*u = a*h-1 ∧ 0 < u := by
  obtain ⟨y,_,c,e⟩ := p.at_boundary j
  have w := p.big
  have m : c ≤ a := by
    have k := Nat.mul_le_mul_right c w
    omega
  have t : r*(a-c) = a*h-1 := by
    rw [Nat.mul_sub,← e,show r*a = a*h+a from by rw [j,Nat.add_mul,Nat.one_mul,mul_comm h a]]
    omega
  have k : 3 ≤ a*h := by
    have z := Nat.mul_le_mul_right h y
    omega
  refine ⟨c,a-c,by omega,t,?_⟩
  by_contra! z
  rw [show a-c=0 by omega,Nat.mul_zero] at t
  omega


/-- Either set of local counts suffices, with the extra class only needed
at the degree remainder r-1. -/
theorem strict_at_minimum [Infinite α] (v : V.Nonempty) (p : Params r a h)
    (u : Uniform P r) (f : P ⊆ V.powerset) (l : SimpleLinks V P)
    {g : α → Role} (t : (h+1 < r ∧ Pattern V P r a h g) ∨
      (r = h+1 ∧ ∃ S, Mixed V S P r a h g)) :
    (AtMost V P (a+1) ∧ ¬AtMost V P a) ∧ Pass V P ∧ Equalities V P ∧ ¬FC V P := by
  rcases t with ⟨s,b⟩|⟨j,S,b⟩
  · obtain ⟨w,g,_,y,z⟩ := failures v p u b f l
    exact ⟨w,g,y s,z⟩
  obtain ⟨w,g,y,z⟩ := mixed_failures v p u b j (p.at_boundary j).1 f l
  refine ⟨⟨w,?_⟩,g,y,z⟩
  intro o
  obtain ⟨q,n,hp⟩ := g
  have e := degree_needed f u o (by have := p.big;omega) (q:=fun i => (q i:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (by exact_mod_cast n)
    (fun i hi => by rw [← real_score];exact_mod_cast hp _ hi)
  have d := p.eqn
  have k := p.pos
  omega

end Frankl.SparseFailure
