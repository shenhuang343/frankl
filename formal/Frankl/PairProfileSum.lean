module

public import Frankl.PairThreePayment

/-!
# Addition and subtraction of dyadic boundary certificates
-/

@[expose] public section
namespace Frankl.PairThree
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma profile_join (n j k : ℕ) : phi n (j+k) ≤ phi n j + phi n k := by
  have a := Frankl.F_join j k
  unfold phi
  rw [Nat.mul_add]
  omega

def AtScale (h s : ℝ) (n : ℕ) :=
  ∃ k : ℕ, k ≤ 2^n ∧ h*2^n = k ∧ (phi n k : ℝ) ≤ s*2^n

lemma AtScale.next (c : AtScale h s n) : AtScale h s (n+1) := by
  obtain ⟨k,e,a,b⟩ := c
  refine ⟨2*k,by rw [pow_succ]; omega,?_,?_⟩
  · rw [pow_succ]
    push_cast
    linarith only [a]
  rw [even_profile,pow_succ]
  push_cast
  linarith only [b]

lemma AtScale.higher (c : AtScale h s n) (b : n ≤ k) : AtScale h s k := by
  induction k,b using Nat.le_induction with
  | base => exact c
  | succ _ _ ih => exact ih.next

lemma add_profile (a : Admissible h s) (b : Admissible t r) (e : h+t ≤ 1) :
    Admissible (h+t) (s+r) := by
  obtain ⟨n,(d : AtScale h s n)⟩ := a
  obtain ⟨m,(g : AtScale t r m)⟩ := b
  let q := max n m
  obtain ⟨j,_,x,w⟩ := d.higher (le_max_left n m)
  obtain ⟨k,_,y,z⟩ := g.higher (le_max_right n m)
  have v : (h+t)*2^q = (↑(j+k) : ℝ) := by rw [add_mul,x,y,Nat.cast_add]
  have u : (↑(j+k) : ℝ) ≤ 2^q := by
    rw [← v]
    exact mul_le_of_le_one_left (by positivity) e
  refine ⟨q,j+k,by exact_mod_cast u,v,?_⟩
  have o : (phi q (j+k):ℝ) ≤ (phi q j:ℝ) + phi q k := by exact_mod_cast profile_join q j k
  rw [add_mul]
  exact le_trans o (add_le_add w z)

lemma subtract_profile (a : Admissible h s) (b : Admissible t r) (e : t ≤ h) :
    Admissible (h-t) (s+r) := by
  have v := (add_profile a.reflect b (by linarith only [e])).reflect
  rwa [show 1-(1-h+t) = h-t by ring] at v


end Frankl.PairThree
