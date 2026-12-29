module

public import Frankl.DisjointProducts

/-!
# Renaming the six-column construction and fixing its internal rows
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable (e : Fin 6 ↪ α)

def firstPair := ({e 0,e 1} : Finset α)
def nextPair := ({e 2,e 3} : Finset α)
def labels := ({e 4,e 5} : Finset α)

lemma rename_inter (f : CubeFamily (Fin 6)) (u : Finset (Fin 6)) :
    rename e f ∩ (u.map e).powerset = rename e (f ∩ u.powerset) := by
  ext X
  simp only [rename,mem_inter,mem_powerset,mem_image]
  constructor
  · rintro ⟨⟨Y,y,rfl⟩,t⟩
    exact ⟨Y,⟨y,map_subset_map.mp t⟩,rfl⟩
  rintro ⟨Y,⟨y,t⟩,rfl⟩
  exact ⟨⟨Y,y,rfl⟩,map_subset_map.mpr t⟩

lemma first_four : four.map e = firstPair e ∪ nextPair e := by
  ext
  simp [four,firstPair,nextPair]
  tauto

lemma six_internal : rename e six ∩ (firstPair e ∪ nextPair e).powerset =
    {∅,firstPair e,nextPair e,firstPair e ∪ nextPair e} := by
  rw [← first_four,rename_inter,six_core]
  simp [rename,firstPair,nextPair,four]

lemma labels_all : points e = firstPair e ∪ nextPair e ∪ labels e := by
  have u : (univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide
  ext
  simp [points,u,firstPair,nextPair,labels]
  tauto

lemma block_sep : Disjoint (firstPair e) (nextPair e) := by
  simp [firstPair,nextPair,e.injective.eq_iff]

lemma labels_sep : Disjoint (labels e) (firstPair e ∪ nextPair e) := by
  simp [firstPair,nextPair,labels,e.injective.eq_iff]

lemma labels_card : #(labels e) = 2 := card_pair (e.injective.ne (by decide))

lemma rename_bias (t : Fin 6) : bias (rename e six) (e t) = bias six t := by
  have u := rename_mark e six t
  rw [← to_mark] at u
  change (bias (rename e six) (e t) : ℝ) = (bias six t : ℝ) at u
  exact_mod_cast u


end Frankl.SharpRay
