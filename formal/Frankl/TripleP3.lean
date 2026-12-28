module

public import Frankl.TableCriteria

/-!
# Integer calculations for the triple component P3

The prescribed triples in order are 123 345 567.
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights

variable {α ι : Type*} [DecidableEq α] {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {t : ι → Fin 7 → CubeFamily α}

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def P3 : Table 7 7 where
  a := 8
  base := ![0, 0, 4, 0, 4, 0, 0]
  size := ![80, 80, 92, 80, 92, 80, 80]
  row := ![![-48, 16, 16, 0, 0, 0, 0],
    ![16, -48, 16, 0, 0, 0, 0],
    ![12, 12, -36, 12, 12, 0, 0],
    ![0, 0, 16, -48, 16, 0, 0],
    ![0, 0, 12, 12, -36, 12, 12],
    ![0, 0, 0, 0, 16, -48, 16],
    ![0, 0, 0, 0, 16, 16, -48]]
  den := 1840

def countsP3 : Fin 7 → ℕ := ![2, 2, 6, 3, 6, 2, 2]

def powersP3 : Fin 22 → Fin 7 → ℕ :=
  ![![2, 2, 5, 3, 5, 2, 2],
    ![3, 3, 6, 4, 6, 3, 3],
    ![2, 2, 4, 3, 4, 2, 2],
    ![3, 3, 5, 4, 5, 3, 3],
    ![2, 2, 3, 3, 3, 2, 2],
    ![4, 4, 5, 6, 5, 4, 4],
    ![3, 3, 3, 4, 3, 3, 3],
    ![2, 2, 2, 3, 2, 2, 2],
    ![4, 4, 3, 5, 3, 4, 4],
    ![3, 3, 2, 4, 2, 3, 3],
    ![5, 5, 3, 7, 3, 5, 5],
    ![4, 4, 2, 5, 2, 4, 4],
    ![5, 5, 2, 6, 2, 5, 5],
    ![5, 5, 2, 7, 2, 5, 5],
    ![3, 3, 1, 4, 1, 3, 3],
    ![7, 7, 2, 9, 2, 7, 7],
    ![4, 4, 1, 5, 1, 4, 4],
    ![5, 5, 1, 6, 1, 5, 5],
    ![5, 5, 1, 7, 1, 5, 5],
    ![6, 6, 1, 8, 1, 6, 6],
    ![7, 7, 1, 9, 1, 7, 7],
    ![8, 8, 1, 10, 1, 8, 8]]

lemma long_P3 : P3.rotationOK countsP3 23 := by decide +kernel

lemma small_P3 : P3.powersOK powersP3 69 := by decide +kernel

theorem use_P3 (p : Matches I v b P3 t) (d : (I : Set ι).PairwiseDisjoint v) :
    Fits (I.biUnion v) (I.biUnion b) 69 :=
  ordinary d p.ground (p.longList long_P3) (by decide) (p.prefix small_P3)

end Frankl.RepeatedBlocks
