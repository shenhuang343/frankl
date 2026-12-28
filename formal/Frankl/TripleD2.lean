module

public import Frankl.TableCriteria

/-!
# Integer calculations for the triple component D2

The prescribed triples in order are 123 124.
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights

variable {α ι : Type*} [DecidableEq α] {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {t : ι → Fin 4 → CubeFamily α}

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def D2 : Table 4 4 where
  a := 4
  base := ![2, 2, 0, 0]
  size := ![11, 11, 10, 10]
  row := ![![-5, 3, 1, 1],
    ![3, -5, 1, 1],
    ![2, 2, -6, 0],
    ![2, 2, 0, -6]]
  den := 110

def countsD2 : Fin 4 → ℕ := ![3, 3, 1, 1]

def powersD2 : Fin 7 → Fin 4 → ℕ :=
  ![![8, 8, 3, 3],
    ![5, 5, 2, 2],
    ![2, 2, 1, 1],
    ![2, 2, 1, 1],
    ![2, 2, 1, 1],
    ![3, 3, 2, 2],
    ![3, 3, 2, 2]]

lemma long_D2 : D2.rotationOK countsD2 8 := by decide +kernel

lemma small_D2 : D2.powersOK powersD2 24 := by decide +kernel

theorem use_D2 (p : Matches I v b D2 t) (d : (I : Set ι).PairwiseDisjoint v) :
    Fits (I.biUnion v) (I.biUnion b) 24 :=
  ordinary d p.ground (p.longList long_D2) (by decide) (p.prefix small_D2)

end Frankl.RepeatedBlocks
