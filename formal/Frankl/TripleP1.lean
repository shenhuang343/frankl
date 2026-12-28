module

public import Frankl.TableCriteria

/-!
# Integer calculations for the triple component P1

The prescribed triples in order are 123.
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights

variable {α ι : Type*} [DecidableEq α] {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {t : ι → Fin 3 → CubeFamily α}

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def P1 : Table 3 3 where
  a := 2
  base := ![0, 0, 0]
  size := ![5, 5, 5]
  row := ![![-3, 1, 1],
    ![1, -3, 1],
    ![1, 1, -3]]
  den := 5

theorem use_P1 (p : Matches I v b P1 t) (d : (I : Set ι).PairwiseDisjoint v) :
    Fits (I.biUnion v) (I.biUnion b) 3 :=
  p.single d (by decide +kernel) (a:=5) (by decide +kernel)
    (by decide) (by decide +kernel)

end Frankl.RepeatedBlocks
