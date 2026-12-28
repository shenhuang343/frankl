module

public import Frankl.TraceTransform

/-!
# The linear part of the trace polynomial

For a missing-point indicator the linear coefficients are determined
by single exchanges of the chosen minimum transversal.
-/
@[expose] public section
namespace Frankl.TracePolynomial
open Finset LocalWeights Transversal

variable {α R : Type*} [DecidableEq α] [CommRing R]
  {P : Finset (Finset α)} {T Y S : Finset α} {f g : Finset α → R}

lemma constant_of_vanish (g : Finset α → R)
    (h : ∀ U ⊆ Y, U.Nonempty → dual g U = 0) : g Y = g ∅ := by
  conv_lhs => rw [← dual_involutive g Y]
  change (∑ U ∈ Y.powerset, (-1 : R)^#U * dual g U) = _
  rw [sum_eq_single (∅ : Finset α)]
  · simp [dual]
  · intro U hu ne
    rw [h U (mem_powerset.mp hu) (ne_empty_iff_nonempty.mp ne),mul_zero]
  · simp

lemma affine (g : Finset α → R)
    (h : ∀ U ⊆ Y, 1 < #U → dual g U = 0) :
    g Y = g ∅ - ∑ i ∈ Y, dual g {i} := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert i Y hi ih =>
    let r := fun U => g U - g (insert i U)
    have zero (U) (su : U ⊆ Y) (nu : U.Nonempty) : dual r U = 0 := by
      have ni : i ∉ U := fun iu => hi (su iu)
      have ge : 1 < #(insert i U) := by
        rw [card_insert_of_notMem ni]
        have := card_pos.mpr nu
        omega
      have z := h _ (insert_subset_insert i su) ge
      rw [dual_insert ni] at z
      simpa [dual,r,mul_sub,sum_sub_distrib] using z
    have eq : g Y - g (insert i Y) = g ∅ - g {i} :=
      constant_of_vanish r zero
    have sing : dual g {i} = g ∅ - g {i} := by
      rw [← insert_empty_eq,dual_insert (notMem_empty i)]
      simp [dual]
    rw [sum_insert hi,sing]
    rw [ih (fun U su => h U (su.trans (subset_insert _ _)))] at eq
    exact by linear_combination -eq

lemma score_term (h : Cover P S) (c : R) : score P (term S c) = c := by
  unfold score
  rw [sum_eq_single (∅ : Finset (Finset α))]
  · simp [merge,term]
  · intro B hb ne
    obtain ⟨A,ha⟩ := ne_empty_iff_nonempty.mp ne
    obtain ⟨na,pa⟩ := mem_erase.mp (mem_powerset.mp hb ha)
    obtain ⟨i,hi,is⟩ := h _ pa na
    have inside : i ∈ merge B := mem_biUnion.mpr ⟨A,ha,hi⟩
    have no : ¬Disjoint (merge B) S := fun ok => disjoint_left.mp ok inside is
    simp [term,no]
  · simp

def exchange (P : Finset (Finset α)) (T : Finset α) (i x : α) : Prop :=
  Cover P (insert x (T.erase i))

lemma exchange_iff {i x : α} :
    exchange P T i x ↔ ∀ A ∈ P, A ≠ ∅ → (∀ j ∈ A, j ∈ T → j = i) → x ∈ A := by
  constructor
  · intro h A ha ne only
    obtain ⟨k,hk,ik⟩ := h _ ha ne
    rcases mem_insert.mp ik with rfl | kt
    · exact hk
    obtain ⟨nk,kt⟩ := mem_erase.mp kt
    exact (nk (only k hk kt)).elim
  · intro h A ha ne
    by_cases some : ∃ j ∈ A, j ∈ T.erase i
    · obtain ⟨j,ja,ok⟩ := some
      exact ⟨j,ja,mem_insert_of_mem ok⟩
    have only (j) (ja : j ∈ A) (jt : j ∈ T) : j = i :=
      by_contra fun no => some ⟨j,ja,mem_erase.mpr ⟨no,jt⟩⟩
    exact ⟨x,h _ ha ne only,mem_insert_self _ _⟩

lemma single_term {i : α} (hi : i ∈ T) (P : Finset (Finset α)) (x : α) (c : R) :
    dual (push P T (term {x} c)) {i} = by
      classical
      exact if exchange P T i x then c else 0 := by
  classical
  rw [coefficient P _ (singleton_subset_iff.mpr hi)]
  have same : (fun X => term {x} c X * term (T \ {i}) 1 X) =
      term (insert x (T.erase i)) c := by
    funext X
    by_cases sx : x ∈ X <;> by_cases tx : Disjoint X (T.erase i) <;>
      simp [term,sdiff_singleton_eq_erase,sx,tx]
  rw [same]
  by_cases he : exchange P T i x
  · simpa [he] using score_term he c
  · simpa [he] using cancel_term he c

theorem missing_linear (h : Least P T) (sy : Y ⊆ T) (x : α) (c : R) :
    push P T (term {x} c) Y = by
      classical
      exact c - ∑ i ∈ Y, if exchange P T i x then c else 0 := by
  classical
  have deg : Degree 1 (term {x} c) := .monomial _ _ (by simp)
  rw [affine _ (fun U hu => vanish h deg (hu.trans sy)),push_empty h.1]
  simp only [term,disjoint_empty_left,↓reduceIte]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact single_term (sy hi) P x c

end Frankl.TracePolynomial
