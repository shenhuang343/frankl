module

public import Frankl.MorrisTests

/-!
# Six quadruples that pass the restricted tests and fail Frankl-completeness
-/

@[expose] public section
namespace Frankl.Restricted
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def seven : Finset ℕ := {1,2,3,4,5,6,7}

def blocks : CubeFamily ℕ :=
  {{1,2,4,5},{1,3,5,6},{2,3,5,6},{3,4,5,6},{1,2,3,7},{1,2,4,7}}

def enlarged := insert ({3,5,6} : Finset ℕ) blocks

def witness : ℕ → ℕ
  | 1 | 2 => 62
  | 3 => 56
  | 4 => 55
  | 5 => 58
  | 6 => 39
  | 7 => 37
  | _ => 0

def potential : ℕ → ℕ
  | 1 | 2 => 36
  | 3 | 4 => 32
  | 5 => 33
  | _ => 22

lemma four : (∀ X ∈ blocks, #X = 4) ∧ #blocks = 6 ∧
    blocks.biUnion id = seven ∧ #seven = 7 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma positive_table :
    ∀ i ∈ seven, 0 < netScore seven blocks witness i ∧
      (64 : ℤ)*witness i ≤ 1023*netScore seven blocks witness i := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma negative_table :
    ∀ i ∈ seven, netScore seven enlarged potential i < 0 := by decide +kernel

theorem passes : Pass seven blocks :=
  ⟨witness,by decide,fun i hi => (positive_table i hi).1.le⟩

theorem failed : ¬FC seven blocks := by
  apply fun h => strict_negative (V:=seven) (P:=enlarged) ⟨1,by decide⟩
    (by decide) potential (by decide) negative_table
    (fun F a b => h F a ((subset_insert ..).trans b))

theorem quadruples : ∃ (V : Finset ℕ) (P : CubeFamily ℕ), #V = 7 ∧ #P = 6 ∧
    P.biUnion id = V ∧ (∀ X ∈ P, #X = 4) ∧ Pass V P ∧ ¬FC V P :=
  ⟨seven,blocks,four.2.2.2,four.2.1,four.2.2.1,four.1,passes,failed⟩

end Frankl.Restricted
