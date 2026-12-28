module

public import Frankl.Transversal

/-!
# Signed measures with vanishing low-order moments

A nonzero function orthogonal to all monomials of degree less than k
has support of size at least 2^k. This works in arbitrary characteristic.
-/
@[expose] public section
namespace Frankl.SignedSupport
open Finset

variable {α R : Type*} [DecidableEq α] [AddCommGroup R]
  {T : Finset α} {D : Finset (Finset α)} {g : Finset α → R} {k : ℕ}

def Cancel (D : Finset (Finset α)) (T : Finset α) (g : Finset α → R) (k : ℕ) : Prop :=
  ∀ S ⊆ T, #S < k → (∑ X ∈ D with Disjoint X S, g X) = 0

lemma split (h : Cancel D T g (k+1)) {i : α} (hi : i ∈ T) :
    Cancel {X ∈ D | i ∉ X} T g k ∧ Cancel {X ∈ D | i ∈ X} T g k := by
  have left : Cancel {X ∈ D | i ∉ X} T g k := by
    intro S sub size
    have bound : #(insert i S) < k+1 := (card_insert_le _ _).trans_lt (by omega)
    have eq : {X ∈ {X ∈ D | i ∉ X} | Disjoint X S} =
        {X ∈ D | Disjoint X (insert i S)} := by
      ext X
      simp [Finset.disjoint_insert_right, and_assoc]
    rw [eq]
    exact h _ (insert_subset hi sub) bound
  refine ⟨left,?_⟩
  intro S sub size
  have eq := sum_filter_add_sum_filter_not {X ∈ D | Disjoint X S} (fun X => i ∈ X) g
  rw [h S sub (by omega)] at eq
  have first : {X ∈ {X ∈ D | Disjoint X S} | i ∈ X} =
      {X ∈ {X ∈ D | i ∈ X} | Disjoint X S} := by
    ext X
    simp [and_right_comm]
  have last : {X ∈ {X ∈ D | Disjoint X S} | i ∉ X} =
      {X ∈ {X ∈ D | i ∉ X} | Disjoint X S} := by
    ext X
    simp [and_right_comm]
  rw [first,last,left S sub size,add_zero] at eq
  exact eq

lemma varied (sub : D ⊆ T.powerset) (ne : D.Nonempty)
    (nz : ∀ X ∈ D, g X ≠ 0) (h : Cancel D T g (k+1)) :
    ∃ i ∈ T, {X ∈ D | i ∉ X}.Nonempty ∧ {X ∈ D | i ∈ X}.Nonempty := by
  obtain ⟨A,ha⟩ := ne
  have zero := h ∅ (empty_subset T) (by simp)
  simp only [disjoint_empty_right] at zero
  by_contra no
  have same (X) (hx : X ∈ D) : X = A := by
    ext i
    constructor
    · intro ix
      by_contra ia
      exact no ⟨i,mem_powerset.mp (sub hx) ix,⟨A,mem_filter.mpr ⟨ha,ia⟩⟩,
        X,mem_filter.mpr ⟨hx,ix⟩⟩
    · intro ia
      by_contra ix
      exact no ⟨i,mem_powerset.mp (sub ha) ia,⟨X,mem_filter.mpr ⟨hx,ix⟩⟩,
        A,mem_filter.mpr ⟨ha,ia⟩⟩
  have eq : D = {A} := Subset.antisymm (fun X hx => mem_singleton.mpr (same X hx))
    (singleton_subset_iff.mpr ha)
  exact nz A ha (by simpa [eq] using zero)

theorem count (sub : D ⊆ T.powerset) (ne : D.Nonempty)
    (nz : ∀ X ∈ D, g X ≠ 0) (h : Cancel D T g k) : 2^k ≤ #D := by
  induction k generalizing D with
  | zero => exact card_pos.mpr ne
  | succ k ih =>
    obtain ⟨i,hi,no,yes⟩ := varied sub ne nz h
    obtain ⟨hl,hr⟩ := split h hi
    have a := ih ((filter_subset _ D).trans sub) no (fun _ hx => nz _ (mem_filter.mp hx).1) hl
    have b := ih ((filter_subset _ D).trans sub) yes (fun _ hx => nz _ (mem_filter.mp hx).1) hr
    have parts := card_filter_add_card_filter_not (s := D) fun X => i ∈ X
    rw [pow_succ]
    omega

end Frankl.SignedSupport
