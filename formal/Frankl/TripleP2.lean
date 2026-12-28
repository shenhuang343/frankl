module

public import Frankl.TableCriteria

/-!
# Integer calculations for the triple component P2

The prescribed triples in order are 123 345.
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights

variable {α ι : Type*} [DecidableEq α] {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {t : ι → Fin 5 → CubeFamily α}

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def P2 : Table 5 5 where
  a := 4
  base := ![0, 0, 2, 0, 0]
  size := ![20, 20, 23, 20, 20]
  row := ![![-12, 4, 4, 0, 0],
    ![4, -12, 4, 0, 0],
    ![3, 3, -9, 3, 3],
    ![0, 0, 4, -12, 4],
    ![0, 0, 4, 4, -12]]
  den := 460

def countsP2 : Fin 5 → ℕ := ![1, 1, 3, 1, 1]

def powersP2 : Fin 6 → Fin 5 → ℕ :=
  ![![2, 2, 4, 2, 2],
    ![1, 1, 2, 1, 1],
    ![1, 1, 2, 1, 1],
    ![2, 2, 3, 2, 2],
    ![2, 2, 3, 2, 2],
    ![1, 1, 1, 1, 1]]

lemma long_P2 : P2.rotationOK countsP2 7 := by decide +kernel

lemma small_P2 : P2.powersOK powersP2 21 := by decide +kernel

theorem use_P2 (p : Matches I v b P2 t) (d : (I : Set ι).PairwiseDisjoint v) :
    Fits (I.biUnion v) (I.biUnion b) 21 :=
  ordinary d p.ground (p.longList long_P2) (by decide) (p.prefix small_P2)

end Frankl.RepeatedBlocks
