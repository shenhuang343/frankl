module

public import Frankl.PadBlocks

/-!
# An odd residual bias after factoring out free singleton columns
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def gap (U : Finset α) (A : CubeFamily α) : ℤ := 2^#U - (#A:ℤ)

omit [DecidableEq α] in
lemma odd_empty : Odd (gap (∅ : Finset α) ∅) := by
  exact ⟨0,by simp [gap]⟩

omit [DecidableEq α] in
lemma odd_gap (v : U.Nonempty) (o : Odd #A) : Odd (gap U A) := by
  obtain ⟨n,e⟩ := o
  obtain ⟨t,y⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr v).ne'
  exact ⟨2^t - (n:ℤ) - 1,by rw [gap,y,pow_succ,e];push_cast;ring⟩

lemma odd_bias (o : Odd #A) (i : α) : Odd (bias A i) := by
  obtain ⟨n,e⟩ := o
  exact ⟨(#(A.filter (i ∈ ·)):ℤ)-n-1,by rw [bias,e];push_cast;ring⟩

lemma odd_core (h : Eligible V P) :
    ∃ A, Balanced P (twinsOf V P) A ∧ Odd (gap (twinsOf V P) A) ∧
      ∀ i ∈ twinsOf V P, Odd (bias A i) := by
  have t := twins_paired h.criterion.1 V
  rcases (twinsOf V P).eq_empty_or_nonempty with e|v
  · refine ⟨∅,empty_balanced t,by rw [e];exact odd_empty,by simp [e]⟩
  obtain ⟨B,a,o⟩ := odd_test h t Subset.rfl
  exact ⟨B,a,odd_gap v o,fun i _ => odd_bias o i⟩

lemma with_free (h : Eligible V P) (b : Balanced P (twinsOf V P) A) :
    Balanced P (covered P) (box A (free V P).powerset) := by
  have t := b.product (full_balanced (free_paired h.criterion.1 V)) (twins_disjoint V P)
  rwa [twins_split] at t

lemma free_gap (a : A ⊆ (twinsOf V P).powerset) :
    gap (covered P) (box A (free V P).powerset) = factor V P * gap (twinsOf V P) A := by
  have u := card_union_of_disjoint (twins_disjoint V P)
  rw [twins_split] at u
  unfold gap factor
  rw [box_card (twins_disjoint V P) a Subset.rfl,card_powerset,u,pow_add]
  push_cast
  ring

lemma free_bias (h : Eligible V P) (b : Balanced P (twinsOf V P) A)
    (o : Odd (gap (twinsOf V P) A)) (f : ∀ i ∈ twinsOf V P, Odd (bias A i)) (hi : i ∈ rest V P) :
    ∃ w : ℤ, bias (padded (covered P) V (box A (free V P).powerset)) i =
      factor V P * (2*w+1) := by
  rcases mem_sdiff.mp hi with ⟨u,v⟩
  have t := with_free h b
  by_cases g : i ∈ covered P
  · have a : i ∈ twinsOf V P := mem_sdiff.mpr ⟨g,v⟩
    obtain ⟨w,y⟩ := f _ a
    refine ⟨w,?_⟩
    rw [pad_inner h.core.1 t.fit g,box_bias (twins_disjoint V P) b.fit Subset.rfl a,
      card_powerset,y,factor]
    push_cast
    rfl
  obtain ⟨w,y⟩ := o
  refine ⟨w,?_⟩
  rw [pad_outer h.core.1 t.fit u g,← gap,free_gap b.fit,y]

theorem odd_block (h : Eligible V P) :
    ∃ A, Balanced P (covered P) A ∧
      (∃ w : ℤ, Odd w ∧ gap (covered P) A = factor V P * w) ∧
      ∀ i ∈ rest V P, ∃ r : ℤ, bias (padded (covered P) V A) i = factor V P * (2*r+1) := by
  obtain ⟨B,b,o,f⟩ := odd_core h
  exact ⟨_,with_free h b,⟨_,o,free_gap b.fit⟩,fun _ u => free_bias h b o f u⟩


end Frankl.NeutralFC
