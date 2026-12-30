module

public import Frankl.NearTable

/-!
# 201 rows on 10 points
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def data6 : Plan 6 := {
  (0,∅),
  (1,{0,1,2,4,5}),
  (1,{0,1,2,3,5}),
  (1,{1,3,4,5}),
  (1,{1,2,4,5}),
  (1,{1,2,3,5}),
  (1,{0,3,4,5}),
  (1,{0,2,4,5}),
  (1,{0,2,3,5}),
  (1,{0,1,4,5}),
  (1,{0,1,3,5}),
  (1,{0,1,2,5}),
  (2,{1,2,3,4}),
  (2,{0,2,3,4}),
  (3,{0,1,3,4}),
  (3,{2,3,4,5}),
  (4,{0,1,2,3,4,5}),
  (4,{0,1,2,3,4}),
  (4,{1,2,3,4,5}),
  (4,{0,2,3,4,5}),
  (4,{0,1,3,4,5})}

lemma proper6 : proper data6 := by
  unfold proper
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

lemma sizes6 : numbers data6 201 := by
  unfold numbers
  decide +kernel

set_option maxHeartbeats 1400000 in
lemma joins6 : chain data6 := by
  unfold chain covers order
  decide +kernel

lemma ex6 : Example data6 201 := ⟨proper6,joins6,sizes6⟩


end Frankl.NearOverlap
