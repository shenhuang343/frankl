module

public import Frankl.LabelTransfer

/-!
# The prescribed internal family in a disjoint product
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma restrict_box (a : A ⊆ U.powerset) (b : B ⊆ W.powerset) (d : Disjoint U W)
    (S : Finset α) :
    box A B ∩ (S ∪ W).powerset = box (A ∩ S.powerset) B := by
  ext Z
  constructor
  · intro z
    obtain ⟨y,t⟩ := mem_inter.mp z
    obtain ⟨X,x,Y,f,rfl⟩ := box_elim y
    have u := mem_powerset.mp (a x)
    have k := mem_powerset.mp t
    have v : X ⊆ S := fun _ h =>
      (mem_union.mp (k (mem_union_left _ h))).resolve_right (disjoint_left.mp d (u h))
    exact box_intro (mem_inter.mpr ⟨x,mem_powerset.mpr v⟩) f
  intro z
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  obtain ⟨w,g⟩ := mem_inter.mp x
  exact mem_inter.mpr ⟨box_intro w y,mem_powerset.mpr (union_subset_union
    (mem_powerset.mp g) (mem_powerset.mp (b y)))⟩

lemma box_assoc (A B C : CubeFamily α) : box (box A B) C = box A (box B C) := by
  ext X
  constructor
  · intro x
    obtain ⟨M,m,N,n,rfl⟩ := box_elim x
    obtain ⟨Y,y,Z,z,rfl⟩ := box_elim m
    rw [union_assoc]
    exact box_intro y (box_intro z n)
  intro x
  obtain ⟨M,m,N,n,rfl⟩ := box_elim x
  obtain ⟨Y,y,Z,z,rfl⟩ := box_elim n
  rw [← union_assoc]
  exact box_intro (box_intro m y) z

lemma two_product (U W : Finset α) :
    box {∅,U} {∅,W} = {∅,U,W,U ∪ W} := by
  ext X
  constructor
  · intro x
    obtain ⟨Y,y,Z,z,rfl⟩ := box_elim x
    simp only [mem_insert,mem_singleton] at y z
    rcases y with rfl|rfl <;> rcases z with rfl|rfl <;> simp
  intro x
  have t (Y) (y : Y ∈ ({∅,U} : CubeFamily α)) (Z) (z : Z ∈ ({∅,W} : CubeFamily α)) :=
    box_intro y z
  simp only [mem_insert,mem_singleton] at x
  rcases x with h|h|h|h <;> subst X
  · simpa using t ∅ (by simp) ∅ (by simp)
  · simpa using t U (by simp) ∅ (by simp)
  · simpa using t ∅ (by simp) W (by simp)
  exact t U (by simp) W (by simp)



variable (e : Fin 6 ↪ α)

def build (C : CubeFamily α) := box (rename e six) (allUnions C)

def auxiliary (C : CubeFamily α) := insert (nextPair e) C

def baseUnion (C : CubeFamily α) := allUnions (insert (firstPair e) (auxiliary e C))

lemma board_eq (C : CubeFamily α) :
    board (auxiliary e C) (e 0) (e 1) = firstPair e ∪ nextPair e ∪ supportOf C := by
  rw [board,auxiliary,support_insert,union_assoc,firstPair]

lemma internal_exact (d : Disjoint (points e) (supportOf C)) :
    build e C ∩ (board (auxiliary e C) (e 0) (e 1)).powerset = baseUnion e C := by
  rw [build,board_eq,restrict_box (rename_fit ..) (all_fit _) d,six_internal,baseUnion,
    auxiliary,all_insert,all_insert,← box_assoc,two_product]

lemma build_fit (C : CubeFamily α) :
    build e C ⊆ (board (auxiliary e C) (e 0) (e 1) ∪ labels e).powerset := by
  have g := box_fit (rename_fit e six) (all_fit C)
  rw [board_eq,union_right_comm,← labels_all]
  exact g

lemma family_closed (C : CubeFamily α) (F : CubeFamily (Fin 6)) (c : LocalWeights.Joined F) :
    LocalWeights.Joined (box (rename e F) (allUnions C)) :=
  box_closed (rename_closed e c) (all_closed C)

attribute [local irreducible] six

lemma build_closed (C : CubeFamily α) : LocalWeights.Joined (build e C) :=
  family_closed e C six six_closed

lemma build_size (d : Disjoint (points e) (supportOf C)) (p : Blocks C) :
    #(build e C) = 36*2^#C := by
  rw [build,box_card d (rename_fit ..) (all_fit _),rename_card,six_size,p.size]


end Frankl.SharpRay
