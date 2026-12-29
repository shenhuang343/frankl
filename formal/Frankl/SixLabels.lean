module

public import Frankl.MinimumRows
public import Frankl.RelabelTests

/-!
# An explicit equality example on six columns
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def six : CubeFamily (Fin 6) := univ.powerset.filter (fun X =>
  (0 ∈ X → 1 ∈ X ∨ 4 ∈ X) ∧ (1 ∈ X → 0 ∈ X ∨ 4 ∈ X) ∧
  (2 ∈ X → 3 ∈ X ∨ 4 ∈ X) ∧ (3 ∈ X → 2 ∈ X ∨ 5 ∈ X) ∧
  (2 ∈ X → 3 ∈ X ∨ 0 ∈ X ∨ 5 ∈ X))

def four : Finset (Fin 6) := {0,1,2,3}

lemma six_size : #six = 36 := by decide +kernel

lemma six_core : six ∩ four.powerset = {∅,{0,1},{2,3},four} := by decide +kernel

lemma six_bias : bias six 0 = 2 ∧ bias six 1 = 0 ∧ bias six 2 = 0 ∧ bias six 3 = 0 := by
  decide +kernel

lemma six_closed : Joined six := by
  intro X x Y y
  simp only [six,mem_filter,mem_powerset,subset_univ,true_and,mem_union] at *
  grind


end Frankl.SharpRay
