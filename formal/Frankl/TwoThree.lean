module

public import Frankl.NeutralCriterion

/-!
# Nonnegative combinations of products of twos and threes
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r x y a b : ℕ}

def Product23 (r x : ℕ) := ∃ j ≤ r, x = 2^(r-j)*3^j

inductive Coins (r : ℕ) : ℕ → Prop
  | zero : Coins r 0
  | add {x y : ℕ} : Coins r x → Coins r y → Coins r (x+y)
  | gen {x : ℕ} : Product23 r x → Coins r x

lemma Product23.one : Product23 0 1 := ⟨0,le_rfl,by simp⟩

lemma Product23.double (h : Product23 r x) : Product23 (r+1) (2*x) := by
  obtain ⟨j,u,rfl⟩ := h
  exact ⟨j,by omega,by rw [show r+1-j = r-j+1 by omega,pow_succ];ring⟩

lemma Product23.triple (h : Product23 r x) : Product23 (r+1) (3*x) := by
  obtain ⟨j,u,rfl⟩ := h
  exact ⟨j+1,by omega,by rw [Nat.add_sub_add_right,pow_succ];ring⟩

lemma Product23.cases (h : Product23 (r+1) x) :
    ∃ y, Product23 r y ∧ (x = 2*y ∨ x = 3*y) := by
  obtain ⟨j,u,rfl⟩ := h
  cases j with
  | zero => exact ⟨2^r,⟨0,by simp⟩,Or.inl (by simp [pow_succ,mul_comm])⟩
  | succ j =>
    refine ⟨2^(r-j)*3^j,⟨j,by omega,rfl⟩,Or.inr ?_⟩
    rw [Nat.add_sub_add_right,pow_succ]
    ring

lemma Coins.scale (h : Coins r x) (n : ℕ) : Coins r (n*x) := by
  induction n with
  | zero => simpa using (Coins.zero (r:=r))
  | succ n ih => rw [Nat.succ_mul];exact ih.add h

lemma Coins.base (n : ℕ) : Coins 0 n := by simpa using (Coins.gen Product23.one).scale n

lemma Coins.double (h : Coins r x) : Coins (r+1) (2*x) := by
  induction h with
  | zero => rw [mul_zero];exact .zero
  | add _ _ ha hb => rw [mul_add];exact ha.add hb
  | gen t => exact .gen t.double

lemma Coins.triple (h : Coins r x) : Coins (r+1) (3*x) := by
  induction h with
  | zero => rw [mul_zero];exact .zero
  | add _ _ ha hb => rw [mul_add];exact ha.add hb
  | gen t => exact .gen t.triple

lemma Coins.small (h : Coins r x) (u : 2 ≤ a) (v : a ≤ 4) : Coins (r+1) (a*x) := by
  rcases (show a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl|rfl|rfl
  · exact h.double
  · exact h.triple
  rw [show 4*x = 2*x + 2*x by omega]
  exact h.double.add h.double

lemma Coins.weaken (h : Coins (r+1) x) : Coins r x := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | gen t =>
    obtain ⟨y,u,e|e⟩ := t.cases
    · exact e.symm ▸ (Coins.gen u).scale 2
    exact e.symm ▸ (Coins.gen u).scale 3



lemma Coins.lower (h : Coins r x) : Coins (r-1) x := by
  cases r
  · exact h
  exact h.weaken

lemma Coins.extend (h : Coins (r-1) x) (u : 2 ≤ a) (v : a ≤ 4) : Coins r (a*x) := by
  cases r
  · exact Coins.base _
  exact h.small u v

lemma Coins.delta (h : Coins r y) (w : Coins (r-1) (y-x)) (k : x ≤ y)
    (t : a = 0 ∨ 2 ≤ a) (u : a ≤ b) (v : b ≤ 4) : Coins r (b*y-a*x) := by
  rcases t with rfl|t
  · simpa using h.scale b
  have e : b*y-a*x = (b-a)*y+a*(y-x) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    have := Nat.mul_le_mul_left a k
    have := Nat.mul_le_mul_right y u
    omega
  rw [e]
  exact (h.scale _).add (w.extend t (u.trans v))

lemma Coins.total {β : Type*} {f : β → ℕ} (D : Finset β) (e : ∀ i ∈ D, Coins r (f i)) :
    Coins r (∑ i ∈ D, f i) := by
  classical
  induction D using Finset.induction_on with
  | empty => rw [sum_empty];exact .zero
  | @insert i D u ih =>
    rw [sum_insert u]
    exact (e i (mem_insert_self ..)).add (ih fun _ h => e _ (mem_insert_of_mem h))

lemma Product23.minimal (h : Product23 r x) : 2^r ≤ x := by
  obtain ⟨j,t,rfl⟩ := h
  calc
    _ = 2^(r-j)*2^j := by rw [← pow_add,Nat.sub_add_cancel t]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

lemma Coins.minimal (h : Coins r x) : x = 0 ∨ 2^r ≤ x := by
  induction h with
  | zero => exact Or.inl rfl
  | gen t => exact Or.inr t.minimal
  | add _ _ ha hb => omega


end Frankl.UniversalFC
