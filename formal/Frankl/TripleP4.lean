module

public import Frankl.TableCriteria

/-!
# Integer calculations for the triple component P4

The prescribed triples in order are 123 345 567 789.
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights

variable {α ι : Type*} [DecidableEq α] {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {t : ι → Fin 10 → CubeFamily α}

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def P4 : Table 10 9 where
  a := 16
  base := ![0, 0, 8, 0, 8, 0, 8, 0, 0]
  size := ![320, 320, 368, 320, 368, 320, 368, 320, 320, 512]
  row := ![![-192, 64, 64, 0, 0, 0, 0, 0, 0],
    ![64, -192, 64, 0, 0, 0, 0, 0, 0],
    ![48, 48, -144, 48, 48, 0, 0, 0, 0],
    ![0, 0, 64, -192, 64, 0, 0, 0, 0],
    ![0, 0, 48, 48, -144, 48, 48, 0, 0],
    ![0, 0, 0, 0, 64, -192, 64, 0, 0],
    ![0, 0, 0, 0, 48, 48, -144, 48, 48],
    ![0, 0, 0, 0, 0, 0, 64, -192, 64],
    ![0, 0, 0, 0, 0, 0, 64, 64, -192],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0]]
  den := 58880

def countsP4 : Fin 10 → ℕ := ![8, 8, 23, 11, 27, 11, 23, 8, 8, 0]

def powersP4 : Fin 16 → Fin 10 → ℕ :=
  ![![7, 7, 18, 10, 21, 10, 18, 7, 7, 0],
    ![5, 5, 11, 7, 13, 7, 11, 5, 5, 0],
    ![8, 8, 16, 12, 19, 12, 16, 8, 8, 0],
    ![7, 7, 12, 10, 14, 10, 12, 7, 7, 0],
    ![10, 10, 15, 15, 18, 15, 15, 10, 10, 0],
    ![13, 13, 17, 19, 20, 19, 17, 13, 13, 0],
    ![9, 9, 10, 13, 12, 13, 10, 9, 9, 0],
    ![10, 10, 10, 15, 12, 15, 10, 10, 10, 0],
    ![7, 7, 6, 10, 7, 10, 6, 7, 7, 0],
    ![12, 12, 9, 18, 11, 18, 9, 12, 12, 0],
    ![17, 17, 11, 25, 13, 25, 11, 17, 17, 0],
    ![9, 9, 5, 13, 6, 13, 5, 9, 9, 0],
    ![13, 13, 6, 18, 7, 18, 6, 13, 13, 0],
    ![12, 12, 5, 17, 6, 17, 5, 12, 12, 0],
    ![16, 16, 6, 23, 7, 23, 6, 16, 16, 0],
    ![19, 19, 6, 27, 7, 27, 6, 19, 19, 0]]

lemma long_P4 : P4.rotationOK countsP4 127 := by decide +kernel

lemma small_P4 : P4.powersOK powersP4 261 := by decide +kernel

def pairOneP4 : Fin 10 → ℕ := ![0, 0, 3, 1, 3, 3, 5, 1, 1, 0]
def pairTwoP4 : Fin 10 → ℕ := ![2, 2, 3, 2, 4, 0, 1, 1, 1, 1]

lemma pair_P4 : P4.pairOK pairOneP4 pairTwoP4 17 := by decide +kernel

lemma first_P4 : P4.powersOK (fun i : Fin 3 => powersP4 (Fin.castLE (by decide) i)) 107 :=
  by decide +kernel

theorem use_P4 (p : Matches I v b P4 t) (d : (I : Set ι).PairwiseDisjoint v) :
    Fits (I.biUnion v) (I.biUnion b) 261 :=
  long_path d p.ground (p.longList long_P4) (p.shortPair pair_P4)
    (N:=107) (by unfold Parameters;decide) (.inl (p.prefix small_P4))
    (p.prefix (r:=3) first_P4)

end Frankl.RepeatedBlocks
