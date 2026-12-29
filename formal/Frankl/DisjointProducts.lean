module

public import Frankl.SixLabels

/-!
# All unions of a family of pairwise disjoint nonempty blocks
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Blocks (C : CubeFamily α) : Prop where
  proper : ∀ X ∈ C, X.Nonempty
  apart : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Disjoint X Y

def allUnions (C : CubeFamily α) := C.powerset.image supportOf

lemma all_in : X ∈ allUnions C ↔ ∃ A ⊆ C, supportOf A = X := by
  simp only [allUnions,mem_image,mem_powerset]

lemma all_fit (C : CubeFamily α) : allUnions C ⊆ (supportOf C).powerset := by
  intro X x
  obtain ⟨A,a,rfl⟩ := all_in.mp x
  exact mem_powerset.mpr (support_sub a)

lemma all_base (u : U ∈ C) : U ∈ allUnions C :=
  all_in.mpr ⟨{U},singleton_subset_iff.mpr u,singleton_support U⟩

lemma all_empty (C : CubeFamily α) : ∅ ∈ allUnions C :=
  all_in.mpr ⟨∅,empty_subset _,by simp [supportOf]⟩

lemma all_closed (C : CubeFamily α) : Joined (allUnions C) := by
  intro X x Y y
  obtain ⟨A,a,rfl⟩ := all_in.mp x
  obtain ⟨B,b,rfl⟩ := all_in.mp y
  exact all_in.mpr ⟨A ∪ B,union_subset a b,by simp [supportOf,union_biUnion]⟩

lemma Blocks.split (p : Blocks C) (u : U ∈ C) :
    Disjoint U (supportOf (C.erase U)) := by
  refine disjoint_left.mpr (fun l v w => ?_)
  obtain ⟨Y,y,t⟩ := support_mem.mp w
  exact disjoint_left.mp (p.apart U u Y (mem_erase.mp y).2 (mem_erase.mp y).1.symm) v t

lemma Blocks.remove (p : Blocks C) (U : Finset α) : Blocks (C.erase U) := by
  exact ⟨fun X x => p.proper X (mem_erase.mp x).2,fun X x Y y =>
    p.apart X (mem_erase.mp x).2 Y (mem_erase.mp y).2⟩

lemma Blocks.add (p : Blocks C) (d : Disjoint U (supportOf C)) (u : U.Nonempty) :
    Blocks (insert U C) := by
  refine ⟨?_,?_⟩
  · intro X x
    rcases mem_insert.mp x with v|v
    · rwa [v]
    exact p.proper _ v
  intro X x Y y n
  rcases mem_insert.mp x with a|a <;> rcases mem_insert.mp y with b|b
  · exact (n (a.trans b.symm)).elim
  · rw [a]
    exact d.mono_right (support_in b)
  · rw [b]
    exact d.symm.mono_left (support_in a)
  exact p.apart _ a _ b n

lemma Blocks.intact (p : Blocks C) (x : X ∈ allUnions C) (u : U ∈ C) :
    SharpRay.intact X U := by
  obtain ⟨A,a,rfl⟩ := all_in.mp x
  by_cases v : U ∈ A
  · exact Or.inr (support_in v)
  have b : A ⊆ C.erase U :=
    fun _ t => mem_erase.mpr ⟨by rintro rfl;contradiction,a t⟩
  exact Or.inl ((p.split u).symm.mono_left (support_sub b))



lemma all_insert (U : Finset α) (C : CubeFamily α) :
    allUnions (insert U C) = box {∅,U} (allUnions C) := by
  apply Subset.antisymm
  · intro X x
    obtain ⟨A,a,rfl⟩ := all_in.mp x
    by_cases u : U ∈ A
    · have y : A.erase U ⊆ C := by
        intro Y v
        obtain ⟨k,g⟩ := mem_erase.mp v
        exact (mem_insert.mp (a g)).resolve_left k
      have b := box_intro (show U ∈ ({∅,U} : CubeFamily α) by simp)
        (all_in.mpr ⟨_,y,rfl⟩)
      rwa [← support_insert,insert_erase u] at b
    have y : A ⊆ C := by
      intro Y v
      exact (mem_insert.mp (a v)).resolve_left (fun e => u (e ▸ v))
    simpa using box_intro (show ∅ ∈ ({∅,U} : CubeFamily α) by simp) (all_in.mpr ⟨_,y,rfl⟩)
  intro X x
  obtain ⟨Y,y,Z,z,rfl⟩ := box_elim x
  obtain ⟨A,a,rfl⟩ := all_in.mp z
  rcases mem_insert.mp y with v|v
  · rw [v,empty_union]
    exact all_in.mpr ⟨A,a.trans (subset_insert ..),rfl⟩
  rw [mem_singleton.mp v,← support_insert]
  exact all_in.mpr ⟨insert U A,insert_subset_iff.mpr
    ⟨mem_insert_self ..,a.trans (subset_insert ..)⟩,rfl⟩

lemma two_fit (U : Finset α) : ({∅,U} : CubeFamily α) ⊆ U.powerset :=
  by simp [insert_subset_iff]

lemma Blocks.size (p : Blocks C) : #(allUnions C) = 2^#C := by
  induction C using Finset.induction_on with
  | empty => simp [allUnions]
  | @insert U C u ih =>
    have a : Disjoint U (supportOf C) := by
      simpa only [erase_insert u] using p.split (mem_insert_self ..)
    have q : Blocks C := by simpa only [erase_insert u] using p.remove U
    have w := (p.proper _ (mem_insert_self ..)).ne_empty
    rw [all_insert,box_card a (two_fit _) (all_fit _),card_pair w.symm,ih q,
      card_insert_of_notMem u,pow_succ']

lemma Blocks.zero (p : Blocks C) (v : i ∈ supportOf C) : bias (allUnions C) i = 0 := by
  obtain ⟨U,u,t⟩ := support_mem.mp v
  have e : allUnions C = box {∅,U} (allUnions (C.erase U)) := by
    rw [← all_insert,insert_erase u]
  rw [e,box_bias (p.split u) (two_fit _) (all_fit _) t,binary_bias t,mul_zero]


end Frankl.SharpRay
