module

public import Frankl.FourthAvoid

/-!
# The upper faces and the cut on the tested cube
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D R : CubeFamily α} {F G : α → CubeFamily α}

def lifted (V : Finset α) (P : CubeFamily α) (i : α) :=
  face₁ i (V.erase i) (coverAt V P i)

def other (V : Finset α) (P : CubeFamily α) (i : α) (D : CubeFamily α) (j : α) :=
  face₁ i (V.erase i) (coverAt V P j) ∩ D

lemma lifted_count (hi : i ∈ V) (P : CubeFamily α) :
    #(lifted V P i) = #(coverAt V P i) := by
  rw [lifted,face_one (coverAt_fit ..) hi,coverAt_col]

lemma lifted_model (hi : i ∈ V) (a : B ⊆ avoid V P ∅ i) :
    lifted V P i ⊆ model (V.erase i) B := by
  have b : B ⊆ (V.erase i).powerset := a.trans (filter_subset ..)
  intro X x
  obtain ⟨v,t⟩ := mem_face₁.mp x
  have z := includes hi (coverAt_fit ..) (coverAt_cut a) t
  obtain ⟨_,u⟩ := (mem_model (part hi b)).mp z
  have r : V \ insert i X = V.erase i \ X := by
    ext
    simp only [mem_sdiff,mem_erase,mem_insert]
    tauto
  rw [r] at u
  exact (mem_model b).mpr ⟨v,u⟩

lemma Half.lift (p : P ⊆ V.powerset) (v : Half V P i A C) : C ⊆ lifted V P i := by
  intro X x
  obtain ⟨a,b⟩ := mem_face₁.mp (v.up x)
  exact mem_face₁.mpr ⟨a,coverAt_sub p _ (mem_filter.mpr ⟨b,mem_insert_self ..⟩)⟩

lemma erase_lift (w : j ∈ V.erase i) (v : X ∈ lifted V P i)
    (n : insert i X ∉ coverAt V P j) : X.erase j ∈ lifted V P i := by
  obtain ⟨a,b⟩ := mem_face₁.mp v
  have u := upper_missing b n
  have t := (mem_filter.mp (mem_inter.mp u).1).1
  rw [erase_insert_of_ne (mem_erase.mp w).1.symm] at t
  exact mem_face₁.mpr ⟨(erase_subset ..).trans a,t⟩

lemma Half.upper (p : P ⊆ V.powerset) (_hi : i ∈ V) (v : Half V P i A C)
    (d : lifted V P i ⊆ D) (r : Rising (V.erase i) D) :
    Upper (V.erase i) C (lifted V P i) D (other V P i D) := by
  refine ⟨⟨?_,?_,?_⟩,v.lift p,d,fun _ _ => inter_subset_right,?_⟩
  · intro j _ X x k hk
    obtain ⟨a,b⟩ := mem_inter.mp x
    obtain ⟨s,t⟩ := mem_face₁.mp a
    have u := rising_cover V P j _ t _ (mem_of_mem_erase hk)
    rw [insert_comm] at u
    exact mem_inter.mpr ⟨mem_face₁.mpr ⟨insert_subset_iff.mpr ⟨hk,s⟩,u⟩,r _ b _ hk⟩
  · intro j hj X x
    have u := coverAt_here (mem_face₁.mp (mem_inter.mp x).1).2
    exact (mem_insert.mp u).resolve_left (mem_erase.mp hj).1
  · intro j _ X x
    obtain ⟨y,u⟩ := mem_filter.mp x
    obtain ⟨s,t⟩ := mem_face₁.mp (v.up y)
    exact mem_inter.mpr ⟨mem_face₁.mpr ⟨s,coverAt_sub p _
      (mem_filter.mpr ⟨t,mem_insert_of_mem u⟩)⟩,d (v.lift p y)⟩
  intro j hj X x n
  exact erase_lift hj x fun u => n (mem_inter.mpr
    ⟨mem_face₁.mpr ⟨(mem_face₁.mp x).1,u⟩,d x⟩)


end Frankl.QuarterFC
