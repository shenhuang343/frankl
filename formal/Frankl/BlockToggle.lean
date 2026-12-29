module

public import Frankl.CoinReduction

/-!
# Adding and removing balanced blocks in a fixed projection
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Toggle (P : CubeFamily α) (U : Finset α) (A : CubeFamily α) : Prop where
  closed : Joined A
  move : ∀ i ∈ U, ∀ j, Mate P i j → ∀ X ∈ A, X ∪ {i,j} ∈ A ∧ X \ {i,j} ∈ A

lemma both_in (a : Paired P U) (v : i ∈ U) (m : Mate P i j) :
    ({i,j} : Finset α) ⊆ U :=
  insert_subset_iff.mpr ⟨v,singleton_subset_iff.mpr (a i v j m)⟩

lemma Toggle.mono (t : Toggle P U A) (v : W ⊆ U) : Toggle P W A :=
  ⟨t.closed,fun i hi => t.move i (v hi)⟩

lemma Toggle.restrict (t : Toggle P U A) (v : W ⊆ U) (p : Paired P W) :
    Toggle P W (A ∩ W.powerset) := by
  refine ⟨?_,?_⟩
  · intro X x Y y
    obtain ⟨u,g⟩ := mem_inter.mp x
    obtain ⟨b,k⟩ := mem_inter.mp y
    exact mem_inter.mpr ⟨t.closed X u Y b,mem_powerset.mpr
      (union_subset (mem_powerset.mp g) (mem_powerset.mp k))⟩
  intro i hi j m X x
  obtain ⟨u,g⟩ := mem_inter.mp x
  have f := t.move i (v hi) j m X u
  exact ⟨mem_inter.mpr ⟨f.1,mem_powerset.mpr
    (union_subset (mem_powerset.mp g) (both_in p hi m))⟩,
    mem_inter.mpr ⟨f.2,mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp g))⟩⟩

lemma Toggle.section (t : Toggle P U A) (p : Paired P U) (Z : Finset α) :
    Toggle P U (fibre A U Z) := by
  refine ⟨(fibre_stable t.closed (empty_subset _) (empty_subset _)).1,?_⟩
  intro i hi j m X x
  obtain ⟨Y,y,e,rfl⟩ := mem_fibre.mp x
  have b := both_in p hi m
  obtain ⟨v,w⟩ := t.move i hi j m Y y
  refine ⟨mem_fibre.mpr ⟨_,v,?_,?_⟩,mem_fibre.mpr ⟨_,w,?_,?_⟩⟩
  · rw [union_sdiff_distrib,e,sdiff_eq_empty_iff_subset.mpr b,union_empty]
  · rw [union_inter_distrib_right,inter_eq_left.mpr b]
  · rw [← e]
    ext l
    simp only [mem_sdiff]
    have g : l ∈ ({i,j} : Finset α) → l ∈ U := fun h => b h
    tauto
  ext l
  simp only [mem_sdiff,mem_inter]
  tauto

lemma Toggle.remove (t : Toggle P U A) (d : Deletable P) (v : W ⊆ U)
    (p : Paired P W) (b : W ⊆ covered P) (x : X ∈ A) : X \ W ∈ A := by
  induction W using Finset.strongInductionOn generalizing X with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with w|⟨i,u⟩
    · simpa [w] using x
    obtain ⟨j,_,m⟩ := d.choose_mate (b u)
    have f : W \ {i,j} ⊂ W := ssubset_iff_of_subset sdiff_subset |>.mpr
      ⟨i,u,fun g => (mem_sdiff.mp g).2 (mem_insert_self ..)⟩
    have k := ih _ f (sdiff_subset.trans v) (p.remove (pair_paired d m))
      (sdiff_subset.trans b) (t.move i (v u) j m X x).2
    rwa [sdiff_sdiff_left,union_sdiff_of_subset (both_in p u m)] at k



lemma Toggle.product (t : Toggle P U A) (d : Deletable P) (p : Paired P U)
    (b : U ⊆ covered P) (v : W ⊆ U) (q : Paired P W) (f : A ⊆ U.powerset) :
    A = box (A ∩ W.powerset) (A ∩ (U \ W).powerset) := by
  apply Subset.antisymm
  · intro X x
    have y := mem_powerset.mp (f x)
    have a : X ∩ W = X \ (U \ W) := by
      ext l
      have : l ∈ X → l ∈ U := fun o => y o
      simp only [mem_inter,mem_sdiff]
      tauto
    have z : X ∩ W ∈ A := a.symm ▸ t.remove d sdiff_subset (p.remove q) (sdiff_subset.trans b) x
    have m := box_intro
      (mem_inter.mpr ⟨z,mem_powerset.mpr inter_subset_right⟩)
      (mem_inter.mpr ⟨t.remove d v q (v.trans b) x,
        mem_powerset.mpr (sdiff_subset_sdiff y (show W ⊆ W from Subset.rfl))⟩)
    rwa [union_comm,sdiff_union_inter] at m
  intro X x
  obtain ⟨Y,y,Z,z,rfl⟩ := box_elim x
  exact t.closed _ (mem_inter.mp y).1 _ (mem_inter.mp z).1

lemma Toggle.count (t : Toggle P U A) (d : Deletable P) (p : Paired P U)
    (b : U ⊆ covered P) (v : W ⊆ U) (q : Paired P W) (f : A ⊆ U.powerset) :
    #A = #(A ∩ W.powerset) * #(A ∩ (U \ W).powerset) := by
  exact (congrArg card (t.product d p b v q f)).trans
    (box_card disjoint_sdiff inter_subset_right inter_subset_right)

lemma Toggle.empty_mem (t : Toggle P U A) (d : Deletable P) (p : Paired P U)
    (b : U ⊆ covered P) (f : A ⊆ U.powerset) (n : A.Nonempty) : ∅ ∈ A := by
  obtain ⟨X,x⟩ := n
  simpa only [sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp (f x))] using
    t.remove d Subset.rfl p b x

lemma Toggle.one_pair (t : Toggle P U A) (d : Deletable P) (p : Paired P U)
    (b : U ⊆ covered P) (f : A ⊆ U.powerset)
    (m : Mate P i j) (u : i ∈ U) :
    (#(A ∩ ({i,j} : Finset α).powerset) = 0 ∨
    2 ≤ #(A ∩ ({i,j} : Finset α).powerset)) ∧ #(A ∩ ({i,j} : Finset α).powerset) ≤ 4 := by
  refine ⟨?_,(card_le_card inter_subset_right).trans ?_⟩
  · rcases A.eq_empty_or_nonempty with e|n
    · exact Or.inl (by simp [e])
    have l := t.empty_mem d p b f n
    have r : ({i,j} : Finset α) ∈ A := by simpa using (t.move i u j m ∅ l).1
    have s : ({∅,{i,j}} : CubeFamily α) ⊆ A ∩ ({i,j} : Finset α).powerset := by
      simp [insert_subset_iff,l,r]
    exact Or.inr ((card_pair (show (∅:Finset α) ≠ {i,j} by simp)).symm.le.trans
      (card_le_card s))
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (two_le i j)


end Frankl.UniversalFC
