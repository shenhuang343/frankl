module

public import Frankl.TwoThree

/-!
# Canonical parity recursion and the exact conductor
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r x : ℕ}

lemma last_product (r : ℕ) : Product23 r (3^r) := ⟨r,le_rfl,by simp⟩

lemma first_product (r : ℕ) : Product23 r (2^r) := ⟨0,by simp⟩

lemma Product23.split (h : Product23 (r+1) x) :
    x = 3^(r+1) ∨ ∃ y, Product23 r y ∧ x = 2*y := by
  obtain ⟨j,u,rfl⟩ := h
  by_cases e : j = r+1
  · exact Or.inl (by simp [e])
  refine Or.inr ⟨_,⟨j,by omega,rfl⟩,?_⟩
  rw [show r+1-j = r-j+1 by omega,pow_succ]
  ring

theorem reduce_iff : Coins (r+1) x ↔
    ∃ a, Coins r a ∧ (x = 2*a ∨ x = 2*a + 3^(r+1)) := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0,.zero,Or.inl rfl⟩
    | gen g =>
      rcases g.split with e|⟨a,t,e⟩
      · exact ⟨0,.zero,Or.inr (by omega)⟩
      exact ⟨a,.gen t,Or.inl e⟩
    | add _ _ ha hb =>
      obtain ⟨a,u,e|e⟩ := ha <;> obtain ⟨b,v,t|t⟩ := hb
      · exact ⟨a+b,u.add v,Or.inl (by omega)⟩
      · exact ⟨a+b,u.add v,Or.inr (by omega)⟩
      · exact ⟨a+b,u.add v,Or.inr (by omega)⟩
      exact ⟨a+b+3^(r+1),(u.add v).add (Coins.gen (last_product (r+1))).weaken,Or.inl (by omega)⟩
  rintro ⟨a,t,rfl|rfl⟩
  · exact t.double
  exact t.double.add (.gen (last_product _))

lemma three_odd (r : ℕ) : Odd ((3:ℕ)^r) :=
  (show Odd (3:ℕ) from ⟨1,rfl⟩).pow

lemma width (r : ℕ) : 4*2^r ≤ 3^(r+1)+1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_succ (3:ℕ) (r+1)]
    have t : 0 < (3:ℕ)^(r+1) := by positivity
    omega

theorem above (h : 3^(r+1) < x + 4*2^r) : Coins r x := by
  induction r generalizing x with
  | zero => exact Coins.base _
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_succ (3:ℕ) (r+1)] at h
    apply reduce_iff.mpr
    obtain ⟨t,u⟩ := three_odd (r+1)
    have w := width r
    by_cases e : x % 2 = 0
    · exact ⟨x/2,ih (by omega),Or.inl (by omega)⟩
    exact ⟨(x-3^(r+1))/2,ih (by omega),Or.inr (by omega)⟩

theorem last_gap (h : 3^(r+1) = x + 4*2^r) : ¬ Coins r x := by
  induction r generalizing x with
  | zero => norm_num at h
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_succ (3:ℕ) (r+1)] at h
    intro a
    obtain ⟨b,t,e|e⟩ := reduce_iff.mp a
    · obtain ⟨w,u⟩ := three_odd (r+1)
      omega
    exact ih (by omega) t

theorem conductor : (∀ y ≥ x, Coins r y) ↔ 3^(r+1) < x + 4*2^r := by
  refine ⟨fun a => ?_,fun h _ u => above (by omega)⟩
  by_contra! n
  exact last_gap (r:=r) (x:=3^(r+1)-4*2^r) (by omega) (a _ (by omega))


end Frankl.UniversalFC
