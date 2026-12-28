module

public import Frankl.TracePolynomial

/-!
# A polynomial on every minimum transversal

The signed trace transform has degree at most the input degree and
cannot introduce any new nonzero trace. Its constant term is unchanged.
-/
@[expose] public section
namespace Frankl.TracePolynomial
open Finset LocalWeights Transversal

variable {α R : Type*} [DecidableEq α] [CommRing R]
  {P : Finset (Finset α)} {T U Y : Finset α} {f g : Finset α → R} {d : ℕ}

def dual (f : Finset α → R) (Y : Finset α) :=
  ∑ U ∈ Y.powerset, (-1 : R)^#U * f U

lemma dual_insert {i : α} (hi : i ∉ Y) (f : Finset α → R) :
    dual f (insert i Y) = dual f Y - dual (fun U => f (insert i U)) Y := by
  unfold dual
  rw [sum_powerset_insert hi,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro U hU
  have mem : i ∉ U := fun h => hi (mem_powerset.mp hU h)
  rw [card_insert_of_notMem mem,pow_succ]
  ring

lemma dual_involutive (f : Finset α → R) (Y : Finset α) : dual (dual f) Y = f Y := by
  induction Y using Finset.induction_on generalizing f with
  | empty => simp [dual]
  | @insert i Y hi ih =>
    rw [dual_insert hi]
    let g := fun U => f (insert i U)
    have eq : dual (fun U => dual f (insert i U)) Y = dual (dual f) Y - dual (dual g) Y := by
      unfold dual
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro U hU
      have mem : i ∉ U := fun h => hi (mem_powerset.mp hU h)
      rw [← mul_sub]
      exact congrArg _ (dual_insert mem f)
    rw [eq,sub_sub_cancel,ih]

def push (P : Finset (Finset α)) (T : Finset α) (f : Finset α → R) (Y : Finset α) :=
  (-1 : R)^#Y * mass P T f Y

lemma push_empty (cov : Cover P T) (f : Finset α → R) : push P T f ∅ = f ∅ := by
  simp [push,mass_empty cov]

lemma push_visible (hp : Joined P) (zero : ∅ ∈ P) (nz : push P T f Y ≠ 0) :
    Y ∈ visible P T f := by
  apply mass_visible hp zero
  intro bad
  simp [push,bad] at nz

theorem coefficient (P : Finset (Finset α)) (f : Finset α → R) (su : U ⊆ T) :
    dual (push P T f) U = score P (fun X => f X * term (T \ U) 1 X) := by
  have eq : {Z ∈ T.powerset | Disjoint Z (T \ U)} = U.powerset := by
    ext Z
    simp only [mem_filter,mem_powerset,disjoint_left,mem_sdiff]
    constructor
    · rintro ⟨zt,no⟩ i hi
      exact by_contra fun miss => no hi ⟨zt hi,miss⟩
    · intro zh
      exact ⟨zh.trans su,fun _ hz v => v.2 (zh hz)⟩
  rw [← aggregate P f sdiff_subset,eq]
  apply sum_congr rfl
  intro Z _
  unfold push
  rw [← mul_assoc,← mul_pow]
  simp

theorem vanish (h : Least P T) (hf : Degree d f) (su : U ⊆ T)
    (big : d < #U) : dual (push P T f) U = 0 := by
  rw [coefficient P f su]
  have k : Degree #(T \ U) (term (T \ U) (1 : R)) := .monomial _ _ le_rfl
  apply annihilate h.2 (hf.mul k)
  have := card_sdiff_add_card_eq_card su
  omega

def polynomial (P : Finset (Finset α)) (T : Finset α) (f : Finset α → R)
    (d : ℕ) (Y : Finset α) : R :=
  ∑ U ∈ T.powerset with #U ≤ d,
    if U ⊆ Y then (-1 : R)^#U * dual (push P T f) U else 0

theorem represent (h : Least P T) (hf : Degree d f) (sy : Y ⊆ T) :
    push P T f Y = polynomial P T f d Y := by
  unfold polynomial
  rw [← sum_filter]
  conv_lhs => rw [← dual_involutive (push P T f) Y]
  unfold dual
  symm
  apply sum_subset
  · intro U hu
    exact mem_powerset.mpr (mem_filter.mp hu).2
  intro U hu miss
  have ut := (mem_powerset.mp hu).trans sy
  have big : d < #U := by
    by_contra! no
    exact miss (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ut,no⟩,mem_powerset.mp hu⟩)
  have := vanish h hf ut big
  rw [show (∑ Z ∈ U.powerset, (-1 : R)^#Z * push P T f Z) = 0 from this,mul_zero]

end Frankl.TracePolynomial
