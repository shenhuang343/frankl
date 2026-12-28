module

public import Frankl.TestBudget

/-!
# Combining repeated rotations without a table of residues
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι : Type*} {I : Finset ι} {v : ι → Finset α} {b : ι → CubeFamily α}
  {m n k l t g q r : ℕ}

def Periodic (I : Finset ι) (v : ι → Finset α) (b : ι → CubeFamily α) (t : ℕ) :=
  ∀ g ≥ t, ∀ q, Cover I v b (q*g) g

lemma adjacent (d : (I : Set ι).PairwiseDisjoint v) (p : Periodic I v b t)
    (gt : t ≤ g) (rq : r ≤ q) : Cover I v b (q*g+r) (2*g+1) := by
  have e : (q-r)*g+r*(g+1)=q*g+r := by
    rw [Nat.sub_mul,Nat.mul_succ,← add_assoc,Nat.sub_add_cancel (Nat.mul_le_mul_right g rq)]
  rw [← e,show 2*g+1 = g+(g+1) by omega]
  exact Cover.add d (p g gt _) (p (g+1) (by omega) _)

lemma divide (d : (I : Set ι).PairwiseDisjoint v) (p : Periodic I v b t)
    (u : 0 < q) (r : ℕ) : Cover I v b (q*t+r) (2*(t+r/q)+1) := by
  have e : q*t+r = q*(t+r/q) + r%q := by rw [mul_add,add_assoc,Nat.div_add_mod]
  rw [e]
  exact adjacent d p (Nat.le_add_right _ _) (Nat.mod_lt r u).le

lemma reserve (d : (I : Set ι).PairwiseDisjoint v) (p : Periodic I v b t)
    (z : k ≤ r) (a : Cover I v b (k+(r-k)%q) l) :
    Cover I v b (q*t+r) (t+(r-k)/q+l) := by
  have e : q*t+r = q*(t+(r-k)/q) + (k+(r-k)%q) := by
    rw [mul_add,add_assoc,← add_assoc (q*((r-k)/q)),add_comm (q*((r-k)/q)),
      add_assoc k,Nat.div_add_mod,Nat.add_sub_of_le z]
  rw [e]
  exact Cover.add d (p _ (Nat.le_add_right _ _) _) a

lemma simple_count (d : (I : Set ι).PairwiseDisjoint v) (p : Periodic I v b t)
    (h : 0 < t) (z : ∀ r < t, Cover I v b r (3*t)) (m : ℕ) :
    Cover I v b m (3*t) := by
  suffices f : ∀ q r : ℕ, r < t → Cover I v b (q*t+r) (3*t) by
    simpa only [mul_comm (m/t),Nat.div_add_mod] using f (m/t) (m%t) (Nat.mod_lt m h)
  intro q r x
  by_cases u : q = 0
  · subst q
    simpa using z r x
  by_cases y : q = 1
  · subst q
    simpa using (p (t+r) (by omega) 1).more (show t+r ≤ 3*t by omega)
  have a : r/q ≤ r/2 := Nat.div_le_div_left (by omega) (by omega)
  exact (divide d p (by omega : 0 < q) r).more (by omega)


def Parameters (t k n l : ℕ) : Prop :=
  (t=127 ∧ k=17 ∧ n=261 ∧ l=107) ∨ (t=224 ∧ k=31 ∧ n=477 ∧ l=238)

lemma reserve_cost (a : Parameters t k n l) (x : r < t) (y : 2 ≤ q)
    (h : 4*q ≤ r) :
    t+(r-k)/q+2*(k+(r-k)%q) ≤ n := by
  have m := Nat.mod_lt (r-k) (show 0 < q by omega)
  unfold Parameters at a
  by_cases j : q = 2
  · subst q
    omega
  have f : (r-k)/q ≤ (r-k)/3 := Nat.div_le_div_left (by omega) (by omega)
  omega

lemma wide_count (d : (I : Set ι).PairwiseDisjoint v) (p : Periodic I v b t)
    (a : Parameters t k n l)
    (z : ∀ r < k, Cover I v b r n)
    (s : ∀ r, 4*r+4 < k → Cover I v b r l)
    (x : ∀ r ≥ k, Cover I v b r (2*r)) (m : ℕ) : Cover I v b m n := by
  have u : 0 < t := by unfold Parameters at a;omega
  suffices f : ∀ q r : ℕ, r < t → Cover I v b (q*t+r) n by
    simpa only [mul_comm (m/t),Nat.div_add_mod] using f (m/t) (m%t) (Nat.mod_lt m u)
  intro q r hr
  by_cases y : q = 0
  · subst q
    rw [zero_mul,zero_add]
    rcases lt_or_ge r k with h|h
    · exact z _ h
    exact (x r h).more (by unfold Parameters at a;omega)
  by_cases j : q = 1
  · subst q
    rw [one_mul]
    exact (show Cover I v b (t+r) (t+r) by
      simpa using p (t+r) (by omega) 1).more (by unfold Parameters at a;omega)
  have g : 2 ≤ q := by omega
  have e : 0 < q := by omega
  by_cases h : 4*q ≤ r
  · rcases le_or_gt k r with c|c
    · exact (reserve d p c (x _ (Nat.le_add_right ..))).more (reserve_cost a hr g h)
    have f : 4*(r%q)+4 < k := by have := Nat.mod_lt r e;omega
    have lq : r/q ≤ r/2 := Nat.div_le_div_left g (by omega)
    have w := reserve d p (Nat.zero_le r) (by simpa using s _ f : Cover I v b (0+(r-0)%q) l)
    rw [Nat.sub_zero] at w
    exact w.more (by unfold Parameters at a;omega)
  have lq : r/q < 4 := (Nat.div_lt_iff_lt_mul e).mpr (by omega)
  exact (divide d p e r).more (by unfold Parameters at a;omega)

end Frankl.RepeatedBlocks
