module

public import Frankl.NearTable

/-!
# 153 rows on 11 points
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def data7 : Plan 7 := {
  (0,∅),
  (1,{1,2,3,4,5,6}),
  (1,{0,2,3,4,5,6}),
  (1,{0,1,3,4,5,6}),
  (1,{0,1,2,4,5,6}),
  (1,{2,3,4,5,6}),
  (1,{1,3,4,5,6}),
  (1,{1,2,4,5,6}),
  (1,{0,3,4,5,6}),
  (1,{0,2,4,5,6}),
  (1,{0,1,4,5,6}),
  (1,{3,4,5,6}),
  (2,{0,1,2,3,5,6}),
  (2,{0,1,2,3,5}),
  (3,{0,1,2,3,4,6}),
  (3,{0,1,2,3,4}),
  (4,{0,1,2,3,4,5,6}),
  (4,{0,1,2,3,4,5})}

lemma proper7 : proper data7 := by
  unfold proper
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

lemma sizes7 : numbers data7 153 := by
  unfold numbers
  decide +kernel

set_option maxHeartbeats 1400000 in
lemma joins7 : chain data7 := by
  unfold chain covers order
  decide +kernel

lemma ex7 : Example data7 153 := ⟨proper7,joins7,sizes7⟩


end Frankl.NearOverlap
