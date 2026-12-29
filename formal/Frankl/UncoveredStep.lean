module

public import Frankl.OddBlocks

/-!
# Changing one uncovered column by twice the singleton factor
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {l : α}

def unitAt (i j : α) : ℤ := if j = i then 1 else 0

lemma outside_paired (u : i ∉ covered P) : Paired P {i} := by
  intro j hj k m
  exact (u ((mem_singleton.mp hj) ▸ m.first)).elim

lemma outer_gap (hi : i ∈ leftOver V P)
    (b : Balanced P (covered P) A) :
    gap (covered P ∪ {i}) (box A ({i} : Finset α).powerset) = 2*gap (covered P) A := by
  have d : Disjoint (covered P) {i} := disjoint_singleton_right.mpr (mem_sdiff.mp hi).2
  rw [gap,gap,card_union_of_disjoint d,box_card d b.fit Subset.rfl,
    card_powerset,card_singleton,pow_add,pow_one]
  push_cast
  ring

lemma pair_of_lifts (h : Eligible V P) (hi : i ∈ leftOver V P)
    (b : Balanced P (covered P) A) (hl : l ∈ V) :
    2*bias (padded (covered P) V A) l -
      bias (padded (covered P ∪ {i}) V (box A ({i} : Finset α).powerset)) l =
        2*gap (covered P) A * unitAt i l := by
  have u := (mem_sdiff.mp hi).2
  have d : Disjoint (covered P) {i} := disjoint_singleton_right.mpr u
  have k := b.product (full_balanced (outside_paired u)) d
  by_cases g : l ∈ covered P
  · have n : l ≠ i := by rintro rfl;contradiction
    rw [pad_inner h.core.1 b.fit g,pad_inner (h.extra hi).1 k.fit (mem_union_left _ g),
      box_bias d b.fit Subset.rfl g,card_powerset,card_singleton,unitAt,ite_eq_right n]
    norm_num
  rw [pad_outer h.core.1 b.fit hl g,← gap]
  by_cases z : l = i
  · subst l
    have s := mem_singleton_self i
    rw [pad_inner (h.extra hi).1 k.fit (mem_union_right _ s),box_bias_right d b.fit Subset.rfl s,
      cube_zero s,unitAt,ite_eq_left rfl]
    ring
  have n : l ∉ covered P ∪ {i} := by simp [g,z]
  rw [pad_outer (h.extra hi).1 k.fit hl n,← gap,outer_gap hi b,unitAt,ite_eq_right z]
  ring

lemma outside_neutral (hi : i ∈ leftOver V P) : Neutral P (unitAt i) := by
  intro j k m
  have l : j ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ m.first)
  have r : k ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ m.symm.first)
  simp [unitAt,l,r]

theorem outside_step [Infinite α] (h : Eligible V P) (hi : i ∈ leftOver V P) :
    BothWays V P (fun l => (2*factor V P)*unitAt i l) := by
  obtain ⟨A,b,⟨w,o,e⟩,_⟩ := odd_block h
  have u := (mem_sdiff.mp hi).2
  have d : Disjoint (covered P) {i} := disjoint_singleton_right.mpr u
  have k := b.product (full_balanced (outside_paired u)) d
  apply h.odd ((outside_neutral hi).mul _) o
  refine (((b.both h h.core).mul 2).sub (k.both h (h.extra hi))).congr (fun l hl => ?_)
  rw [pair_of_lifts h hi b hl,e]
  ring


end Frankl.NeutralFC
