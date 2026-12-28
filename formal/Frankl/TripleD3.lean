module

public import Frankl.TableCriteria

/-!
# Integer calculations for the triple component D3

The prescribed triples in order are 123 124 356.
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights

variable {α ι : Type*} [DecidableEq α] {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {t : ι → Fin 6 → CubeFamily α}

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def D3 : Table 6 6 where
  a := 7
  base := ![3, 3, 3, -1, -1, -1]
  size := ![44, 44, 46, 40, 40, 40]
  row := ![![-20, 12, 4, 4, 0, 0],
    ![12, -20, 4, 4, 0, 0],
    ![6, 6, -18, 0, 6, 6],
    ![8, 8, 0, -24, 0, 0],
    ![0, 0, 8, 0, -24, 8],
    ![0, 0, 8, 0, 8, -24]]
  den := 10120

def countsD3 : Fin 6 → ℕ := ![6, 6, 5, 2, 2, 2]

def powersD3 : Fin 22 → Fin 6 → ℕ :=
  ![![13, 13, 10, 5, 4, 4],
    ![8, 8, 6, 3, 3, 3],
    ![6, 6, 4, 3, 2, 2],
    ![8, 8, 5, 4, 3, 3],
    ![5, 5, 3, 3, 2, 2],
    ![8, 8, 5, 5, 4, 4],
    ![5, 5, 3, 3, 3, 3],
    ![4, 4, 2, 3, 2, 2],
    ![8, 8, 4, 6, 5, 5],
    ![4, 4, 2, 4, 3, 3],
    ![6, 6, 3, 6, 5, 5],
    ![2, 2, 1, 2, 2, 2],
    ![7, 7, 3, 8, 7, 7],
    ![5, 5, 2, 6, 5, 5],
    ![5, 5, 2, 7, 6, 6],
    ![5, 5, 2, 7, 7, 7],
    ![5, 5, 2, 8, 8, 8],
    ![5, 5, 2, 9, 9, 9],
    ![3, 3, 1, 6, 5, 5],
    ![3, 3, 1, 7, 6, 6],
    ![3, 3, 1, 7, 7, 7],
    ![3, 3, 1, 8, 8, 8]]

lemma long_D3 : D3.rotationOK countsD3 23 := by decide +kernel

lemma small_D3 : D3.powersOK powersD3 69 := by decide +kernel

theorem use_D3 (p : Matches I v b D3 t) (d : (I : Set ι).PairwiseDisjoint v) :
    Fits (I.biUnion v) (I.biUnion b) 69 :=
  ordinary d p.ground (p.longList long_D3) (by decide) (p.prefix small_D3)

end Frankl.RepeatedBlocks
