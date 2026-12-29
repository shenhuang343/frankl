module

public import Frankl.UncoveredStep

/-!
# Exchanging the two ends of a short pair
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma pair_inside (m : Mate P i j) : ({i,j} : Finset α) ⊆ covered P :=
  insert_subset_iff.mpr ⟨m.first,singleton_subset_iff.mpr m.symm.first⟩

lemma pair_twins (m : Mate P i j) (e : i ≠ j) (V : Finset α) :
    ({i,j} : Finset α) ⊆ twinsOf V P :=
  insert_subset_iff.mpr
    ⟨twins_mem m e V,singleton_subset_iff.mpr (twins_mem m.symm e.symm V)⟩

lemma without_twins (u : U ⊆ twinsOf V P) :
    (twinsOf V P \ U) ∪ free V P = covered P \ U := by
  have a := (twins_disjoint V P).mono_left u
  have b := free_covered V P
  ext l
  simp only [twinsOf,mem_union,mem_sdiff]
  have t : l ∈ U → l ∉ free V P := fun x => disjoint_left.mp a x
  have w : l ∈ free V P → l ∈ covered P := fun g => b g
  tauto

lemma odd_complement (h : Eligible V P) (m : Mate P i j) (e : i ≠ j) :
    ∃ B, Balanced P (covered P \ {i,j}) B ∧
      ∃ w : ℤ, Odd w ∧ (#B:ℤ) = factor V P*w := by
  have d := h.criterion.1
  obtain ⟨A,a,o⟩ := odd_test h ((twins_paired d V).remove (pair_paired d m)) sdiff_subset
  have g := (twins_disjoint V P).mono_left (sdiff_subset (t:={i,j}))
  have b := a.product (full_balanced (free_paired d V)) g
  rw [without_twins (pair_twins m e V)] at b
  refine ⟨_,b,#A,by exact_mod_cast o,?_⟩
  rw [box_card g a.fit Subset.rfl,card_powerset,factor]
  push_cast
  ring

lemma neutral_switch (d : Deletable P) (m : Mate P i j) : Neutral P (switch i j) := by
  intro k l a
  have t : k = i ↔ l = j :=
    ⟨by rintro rfl;exact a.unique d m,by rintro rfl;exact a.symm.unique d m.symm⟩
  have u : k = j ↔ l = i :=
    ⟨by rintro rfl;exact a.unique d m.symm,by rintro rfl;exact a.symm.unique d m⟩
  simp only [switch,t,u]
  ring



lemma fill_pair (m : Mate P i j) (b : Balanced P (covered P \ {i,j}) B)
    (a : Balanced P {i,j} A) : Balanced P (covered P) (box A B) := by
  have t := a.product b disjoint_sdiff
  rwa [union_sdiff_of_subset (pair_inside m)] at t

lemma exchange_value (h : Eligible V P) (m : Mate P i j) (e : i ≠ j)
    (b : Balanced P (covered P \ {i,j}) B) {l : α} (u : l ∈ V) :
    bias (padded (covered P) V (box (states j i) B)) l -
    bias (padded (covered P) V (box (states i j) B)) l =
      2*(#B:ℤ)*switch i j l := by
  have a := states_balanced h.criterion.1 m e
  have c := states_balanced h.criterion.1 m.symm e.symm
  rw [pair_comm j] at c
  have t : Disjoint ({i,j} : Finset α) (covered P \ {i,j}) := disjoint_sdiff
  by_cases g : l ∈ covered P
  · rw [pad_inner h.core.1 (fill_pair m b c).fit g,pad_inner h.core.1 (fill_pair m b a).fit g]
    by_cases v : l ∈ ({i,j} : Finset α)
    · rw [box_bias t c.fit b.fit v,box_bias t a.fit b.fit v,states_value e v,
        states_value e.symm (by rwa [pair_comm j])]
      rcases mem_insert.mp v with w|w
      · simp [w,switch,e];ring
      simp [mem_singleton.mp w,switch,e.symm];ring
    have r := mem_sdiff.mpr ⟨g,v⟩
    rw [box_bias_right t c.fit b.fit r,box_bias_right t a.fit b.fit r,
      states_size e.symm,states_size e]
    simp only [mem_insert,mem_singleton,not_or] at v
    simp [switch,v]
  have n : l ∉ ({i,j} : Finset α) := fun x => g (pair_inside m x)
  rw [pad_outer h.core.1 (fill_pair m b c).fit u g,pad_outer h.core.1 (fill_pair m b a).fit u g,
    box_card t c.fit b.fit,box_card t a.fit b.fit,states_size e.symm,states_size e]
  simp only [mem_insert,mem_singleton,not_or] at n
  simp [switch,n]

theorem exchange_step [Infinite α] (h : Eligible V P) (m : Mate P i j) :
    BothWays V P (fun l => (2*factor V P)*switch i j l) := by
  by_cases e : i = j
  · simpa [switch,e,BothWays] using Adds.zero V P
  have e : i ≠ j := e
  obtain ⟨B,b,w,o,f⟩ := odd_complement h m e
  have a := states_balanced h.criterion.1 m e
  have c := states_balanced h.criterion.1 m.symm e.symm
  rw [pair_comm j] at c
  apply h.odd ((neutral_switch h.criterion.1 m).mul _) o
  refine (((fill_pair m b c).both h h.core).sub ((fill_pair m b a).both h h.core)).congr
    (fun l u => ?_)
  rw [exchange_value h m e b u,f]
  ring


end Frankl.NeutralFC
