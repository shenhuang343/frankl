module

public import Frankl.BalanceTable

/-!
# Finite arithmetic criteria for component lists
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι : Type*} {I : Finset ι} {v : ι → Finset α} {b : ι → CubeFamily α}
  {n m k l r : ℕ} {A' : Table n l} {c u : Fin n → ℕ} {t : ι → Fin n → CubeFamily α}

abbrev Table.rotationOK (A : Table n l) (c : Fin n → ℕ) (m : ℕ) : Prop :=
  0 < A.den ∧ (∀ i, (A.den / A.size i)*A.size i = A.den) ∧
  (∑ j, c j = m) ∧ A.den*A.a^m ≤ A.mass c ∧ ∀ j, A.total c j ≤ -1

abbrev Table.pairOK (A : Table n l) (c u : Fin n → ℕ) (m : ℕ) : Prop :=
  0 < A.den ∧ (∀ i, (A.den / A.size i)*A.size i = A.den) ∧
  (∑ j, c j = m) ∧ (∑ j, u j = m) ∧
  ∀ j, (A.mass c:ℤ)*A.total c j + (A.mass u:ℤ)*A.total u j ≤ -(A.den:ℤ)*(A.a:ℤ)^m

abbrev Table.powersOK (A : Table n l) (f : Fin r → Fin n → ℕ) (k : ℕ) : Prop :=
  ∀ u, (∑ j, f u j) ≤ k ∧ ∀ j, A.synchronous (f u) (u.val+1) j < 0

lemma Matches.longList (p : Matches I v b A' t) (h : A'.rotationOK c m) : Rotation I v b m :=
  p.rotation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

lemma Matches.shortPair (p : Matches I v b A' t) (h : A'.pairOK c u m) : Pair I v b m :=
  p.pair h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

lemma Matches.prefix (p : Matches I v b A' t) {f : Fin r → Fin n → ℕ} (h : A'.powersOK f k) :
    Short I v b (r+1) k := by
  intro a e z
  let i : Fin r := ⟨a-1,by omega⟩
  have y := p.power (h i).2
  rw [show i.val+1=a from Nat.sub_add_cancel e] at y
  exact ⟨_,(h i).1,y⟩

lemma Matches.single (p : Matches I v b A' t) (d : (I : Set ι).PairwiseDisjoint v)
    (h : ∀ j, A'.base j = 0) {a : ℕ} (w : ∀ i, A'.size i = a) (g : 0 < a)
    (s : ∀ j, (∑ w, A'.row w j) < 0) :
    Fits (I.biUnion v) (I.biUnion b) n := by
  have f : ∀ j, A'.synchronous (fun _ => 1) #I j < 0 := by
    intro j
    simp only [Table.synchronous,h,max_self,mul_zero,zero_add,w,Nat.cast_one,one_mul,← mul_sum]
    exact mul_neg_of_pos_of_neg (by positivity) (s j)
  simpa using (p.power f).apply d I Subset.rfl rfl

end Frankl.RepeatedBlocks
