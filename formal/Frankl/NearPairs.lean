module

public import Frankl.NearGap

/-!
# Sets of size one or two with some singletons forbidden
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

def used (A : CubeFamily α) := A.biUnion id

lemma used_iff : i ∈ used A ↔ ∃ X ∈ A, i ∈ X := mem_biUnion
lemma used_sub (x : X ∈ A) : X ⊆ used A := fun _ h => used_iff.mpr ⟨X,x,h⟩

lemma used_union (A C : CubeFamily α) : used (A ∪ C) = used A ∪ used C := by
  ext
  simp only [used_iff,mem_union]
  aesop

structure Few (A : CubeFamily α) : Prop where
  live : ∀ X ∈ A, X.Nonempty
  small : ∀ X ∈ A, #X ≤ 2

lemma Few.combine (a : Few A) (c : Few C) : Few (A ∪ C) := by
  constructor
  · exact fun X x => (mem_union.mp x).elim (a.live X) (c.live X)
  exact fun X x => (mem_union.mp x).elim (a.small X) (c.small X)

def options (U V : Finset α) := (U \ V).powersetCard 1 ∪ U.powersetCard 2

lemma option_count (h : V ⊆ U) : #(options U V) ≤ #U-#V+(#U).choose 2 := by
  refine (card_union_le ..).trans ?_
  rw [card_powersetCard,card_powersetCard,card_sdiff_of_subset h,Nat.choose_one_right]

lemma Few.into (a : Few A) (x : X ∈ A) (d : X ⊆ U) (v : ∀ i ∈ V, {i} ∉ A) :
    X ∈ options U V := by
  have t := a.small _ x
  have j := card_pos.mpr (a.live _ x)
  by_cases f : #X = 2
  · exact mem_union_right _ (mem_powersetCard.mpr ⟨d,f⟩)
  have w : #X = 1 := by omega
  refine mem_union_left _ (mem_powersetCard.mpr ⟨?_,w⟩)
  obtain ⟨i,rfl⟩ := card_eq_one.mp w
  exact singleton_subset_iff.mpr (mem_sdiff.mpr
    ⟨singleton_subset_iff.mp d,fun u => v i u x⟩)

omit [DecidableEq α] in
lemma Few.two (a : Few A) (x : X ∈ A) (d : X ⊆ U)
    (v : ∀ i ∈ U, {i} ∉ A) : X ∈ U.powersetCard 2 := by
  have t := a.small _ x
  have j := card_pos.mpr (a.live _ x)
  refine mem_powersetCard.mpr ⟨d,?_⟩
  by_contra h
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show #X = 1 by omega)
  exact v i (singleton_subset_iff.mp d) x

lemma Few.many (a : Few A) (h : 11 ≤ #A) : 5 ≤ #(used A) := by
  have v := card_le_card (show A ⊆ options (used A) ∅ from fun _ x =>
    a.into x (used_sub x) (by simp))
  have u := v.trans (option_count (empty_subset _))
  by_contra! t
  have y := Nat.choose_le_choose 2 (show #(used A) ≤ 4 by omega)
  rw [show Nat.choose 4 2 = 6 by decide] at y
  omega


end Frankl.NearOverlap
