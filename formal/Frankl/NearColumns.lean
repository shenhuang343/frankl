module

public import Frankl.ExactCounts

/-!
# Uniformly one short of twice the count in a quadratic ambient set
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def Fits (n N : ℕ) := ∃ m b s r : ℕ, n ≤ m^2 ∧ n*m ≤ 2^b ∧
  0 < r ∧ 2*n+1 ≤ s.choose r ∧ n + (((n-1)^2+b)+s) ≤ N

lemma strip (k : ℕ) : 14+2*k ≤ (4+k)^2 ∧ (14+2*k)*(4+k) ≤ 2^(6+k) ∧
    2*(14+2*k)+1 ≤ (7+k).choose 3 := by
  induction k with
  | zero => decide
  | succ k u =>
    obtain ⟨a,b,c⟩ := u
    refine ⟨by nlinarith,?_,?_⟩
    · rw [← Nat.add_assoc 6 k 1,pow_succ]
      nlinarith
    rw [← Nat.add_assoc,show 3 = 2+1 by rfl,Nat.choose_succ_succ',show 2+1 = 3 by rfl]
    have t := Nat.choose_le_choose 2 (show 7 ≤ 7+k by omega)
    rw [show Nat.choose 7 2 = 21 by decide] at t
    omega

lemma fit_large {n : ℕ} (v : 13 ≤ n) : Fits n (n^2+1) := by
  let k := (n-13)/2
  have t : 13+2*k ≤ n ∧ n ≤ 14+2*k := by unfold k;omega
  obtain ⟨r,h,w⟩ := strip k
  refine ⟨4+k,6+k,7+k,3,by omega,?_,by decide,by omega,?_⟩
  · exact (Nat.mul_le_mul_right _ t.2).trans h
  have e : n^2 = (n-1)^2 + 2*(n-1)+1 := by
    calc
      _ = (n-1+1)^2 := congrArg (· ^ 2) (by omega)
      _ = _ := by ring
  omega

lemma fit_small {n : ℕ} (v : 1 ≤ n) (u : n ≤ 12) : Fits n (n^2+6) := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,0,3,1,by decide⟩
  · exact ⟨2,2,4,2,by decide⟩
  · exact ⟨2,3,5,2,by decide⟩
  · exact ⟨2,3,5,2,by decide⟩
  · exact ⟨3,4,6,3,by decide⟩
  · exact ⟨3,5,6,3,by decide⟩
  · exact ⟨3,5,6,3,by decide⟩
  · exact ⟨3,5,6,3,by decide⟩
  · exact ⟨3,5,6,3,by decide⟩
  · exact ⟨4,6,7,3,by decide⟩
  · exact ⟨4,6,7,3,by decide⟩
  · exact ⟨4,6,7,3,by decide⟩

def ambient (n : ℕ) := if 13 ≤ n then n^2+1 else n^2+6

lemma fits_ambient {n : ℕ} (v : 1 ≤ n) : Fits n (ambient n) := by
  unfold ambient
  split
  · exact fit_large (by omega)
  exact fit_small v (by omega)

variable {L : Finset α}

theorem controlled (p : P ⊆ V.powerset) (f : Joined P) (d : ¬ FC V P)
    (n : V.Nonempty) (u : V ⊆ L) (l : ambient #V ≤ #L) :
    ∃ F ⊆ L.powerset, Joined F ∧ F ∩ V.powerset = P ∧
      ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) + 1 = #F := by
  obtain ⟨m,b,s,r,g,y,q,e,t⟩ := fits_ambient (card_pos.mpr n)
  exact bounded_near p f d n g u (t.trans l) y q e

theorem large (p : P ⊆ V.powerset) (f : Joined P) (d : ¬ FC V P)
    (n : 13 ≤ #V) (u : V ⊆ L) (l : (#V)^2+1 ≤ #L) :
    ∃ F ⊆ L.powerset, Joined F ∧ F ∩ V.powerset = P ∧
      ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) + 1 = #F :=
  controlled p f d (card_pos.mp (by omega)) u (by rwa [ambient,ite_eq_left n])


end Frankl.SignedFC
