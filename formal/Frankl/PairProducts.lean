module

public import Frankl.BlockToggle

/-!
# Counting two nested products of balanced pairs
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma half_sub_pair (u : ({i,j} : Finset α) ⊆ U) (e : i ≠ j) :
    #U/2 = #(U \ {i,j})/2 + 1 := by
  have w := card_sdiff_add_card_eq_card u
  rw [card_pair e] at w
  omega

theorem nested_products (h : Eligible V P) (a : Toggle P U A) (b : Toggle P U B)
    (f : A ⊆ B) (g : B ⊆ U.powerset) (p : Paired P U) (w : U ⊆ twinsOf V P) :
    Coins (#U/2) #B ∧ Coins (#U/2-1) (#B-#A) := by
  induction U using Finset.strongInductionOn generalizing A B with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with z|z
    · rw [z,card_empty]
      exact ⟨Coins.base _,Coins.base _⟩
    have d := h.criterion.1
    obtain ⟨i,j,m,e,u⟩ := pick_pair h p w z
    have q := pair_paired d m
    have t := w.trans (twins_sub V P)
    have v := u (mem_insert_self ..)
    have y : U \ {i,j} ⊂ U := ssubset_iff_of_subset sdiff_subset |>.mpr
      ⟨i,v,fun k => (mem_sdiff.mp k).2 (mem_insert_self ..)⟩
    have s := p.remove q
    obtain ⟨c,x⟩ := ih _ y (a.restrict sdiff_subset s) (b.restrict sdiff_subset s)
      (inter_subset_inter f Subset.rfl) inter_subset_right s (sdiff_subset.trans w)
    obtain ⟨l,k⟩ := b.one_pair d p t g m v
    have r := (a.one_pair d p t (f.trans g) m v).1
    rw [half_sub_pair u e,b.count d p t u q g,a.count d p t u q (f.trans g),Nat.add_sub_cancel]
    refine ⟨?_,Coins.delta c x (card_le_card (inter_subset_inter f Subset.rfl))
      r (card_le_card (inter_subset_inter f Subset.rfl)) k⟩
    rcases l with l|l
    · rw [l,zero_mul]
      exact .zero
    exact c.small l k

lemma all_singletons (h : Eligible V P) (a : Toggle P U A) (p : Paired P U)
    (v : free V P ⊆ U) (b : U ⊆ covered P) (f : A ⊆ U.powerset) (n : A.Nonempty) :
    A ∩ (free V P).powerset = (free V P).powerset := by
  refine inter_eq_right.mpr (fun X x => ?_)
  have u := mem_powerset.mp x
  clear x
  induction X using Finset.induction_on with
  | empty => exact a.empty_mem h.criterion.1 p b f n
  | @insert i X _ ih =>
    obtain ⟨t,g⟩ := insert_subset_iff.mp u
    have k := (a.move i (v t) i (in_free t) X (ih g)).1
    simpa [union_comm] using k

theorem remove_free (h : Eligible V P) (a : Toggle P U A)
    (p : Paired P U) (v : free V P ⊆ U) (b : U ⊆ covered P) (f : A ⊆ U.powerset) :
    #A = 2^#(free V P) * #(A ∩ (U \ free V P).powerset) := by
  rcases A.eq_empty_or_nonempty with e|e
  · simp [e]
  rw [a.count h.criterion.1 p b v (free_paired h.criterion.1 V) f,
    all_singletons h a p v b f e,card_powerset]


end Frankl.UniversalFC
