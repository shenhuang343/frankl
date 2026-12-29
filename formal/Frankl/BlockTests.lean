module

public import Frankl.PairDomains

/-!
# Products of tests respecting the short blocks
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure BlockTest (P : CubeFamily α) (U : Finset α) (B : CubeFamily α) : Prop where
  fit : B ⊆ U.powerset
  closed : Joined B
  add : ∀ X ∈ B, ∀ Y ∈ P, Y ⊆ covered P → X ∪ (Y ∩ U) ∈ B

structure Balanced (P : CubeFamily α) (U : Finset α) (B : CubeFamily α)
    : Prop extends BlockTest P U B where
  paired : Paired P U
  match_sum : ∀ i ∈ U, ∀ j, Mate P i j → bias B i + bias B j = 0

lemma box_bias (t : Disjoint U W) (p : A ⊆ U.powerset) (q : B ⊆ W.powerset)
    (u : i ∈ U) : bias (box A B) i = (#B:ℤ)*bias A i := by
  have f := box_mark t p q u
  rw [← to_mark,← to_mark] at f
  exact_mod_cast f

lemma box_bias_right (t : Disjoint U W) (p : A ⊆ U.powerset) (q : B ⊆ W.powerset)
    (u : i ∈ W) : bias (box A B) i = (#A:ℤ)*bias B i := by
  rw [box_symm,box_bias t.symm q p u]

lemma BlockTest.product (a : BlockTest P U A) (b : BlockTest P W B) :
    BlockTest P (U ∪ W) (box A B) := by
  refine ⟨box_fit a.fit b.fit,box_closed a.closed b.closed,fun _ x Y y s => ?_⟩
  obtain ⟨M,g,N,f,rfl⟩ := box_elim x
  rw [inter_union_distrib_left,union_union_union_comm]
  exact box_intro (a.add _ g _ y s) (b.add _ f _ y s)

lemma Balanced.product (a : Balanced P U A) (b : Balanced P W B) (d : Disjoint U W) :
    Balanced P (U ∪ W) (box A B) := by
  refine ⟨a.toBlockTest.product b.toBlockTest,a.paired.combine b.paired,fun i hi j m => ?_⟩
  rcases mem_union.mp hi with h|h
  · rw [box_bias d a.fit b.fit h,box_bias d a.fit b.fit (a.paired _ h _ m),← mul_add,
      a.match_sum _ h _ m,mul_zero]
  rw [box_bias_right d a.fit b.fit h,box_bias_right d a.fit b.fit (b.paired _ h _ m),← mul_add,
    b.match_sum _ h _ m,mul_zero]

lemma full_test (P : CubeFamily α) (U : Finset α) : BlockTest P U U.powerset := by
  refine ⟨Subset.rfl,fun _ x _ y => mem_powerset.mpr
    (union_subset (mem_powerset.mp x) (mem_powerset.mp y)),fun _ x _ _ _ => ?_⟩
  exact mem_powerset.mpr (union_subset (mem_powerset.mp x) inter_subset_right)

lemma cube_zero (hi : i ∈ U) : bias U.powerset i = 0 := by
  have e := cube_mark hi
  rw [← to_mark] at e
  exact_mod_cast e

lemma full_balanced (d : Paired P U) : Balanced P U U.powerset :=
  ⟨full_test ..,d,fun _ h _ m => by rw [cube_zero h,cube_zero (d _ h _ m),add_zero]⟩

lemma empty_balanced (d : Paired P U) : Balanced P U ∅ :=
  ⟨⟨empty_subset _,by simp [LocalWeights.Joined],by simp⟩,d,by simp [bias]⟩

lemma pair_block (d : Deletable P) (m : Mate P i j)
    (a : A ⊆ ({i,j} : Finset α).powerset) (u : ({i,j} : Finset α) ∈ A) (c : Joined A) :
    BlockTest P {i,j} A := by
  refine ⟨a,c,fun X x Y y s => ?_⟩
  rcases pair_trace d m y s with h|h
  · rwa [h,union_empty]
  rwa [h,union_eq_right.mpr (mem_powerset.mp (a x))]

lemma pair_balanced (d : Deletable P) (m : Mate P i j)
    (a : BlockTest P {i,j} A) (u : bias A i + bias A j = 0) :
    Balanced P {i,j} A := by
  refine ⟨a,pair_paired d m,fun k hk l g => ?_⟩
  rcases mem_insert.mp hk with e|e
  · subst k
    rwa [g.unique d m]
  obtain rfl := mem_singleton.mp e
  rwa [g.unique d m.symm,add_comm]


end Frankl.NeutralFC
